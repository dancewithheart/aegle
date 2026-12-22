module Aegle.Cli.Index
  ( index,
    status,
    checkConfig,
    indexInto,
    newStore,
    indexSettings,
    legacySettings,
    Command (..),
  )
where

import Aegle.Cli.Heartbeat
import Aegle.Cli.LogFiles
import Aegle.Database.Backend (DbBuilder, ModuleFragment (..), moduleContent)
import Aegle.Database.Backend.PostgreSQL
import Aegle.Index qualified as Index
import Aegle.Index.Statistics
import Aegle.Prelude
import Control.Exception
import Control.Foldl qualified as Foldl
import Data.Aeson as JSON
import Data.List (inits)
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Vector qualified as V
import Data.Yaml as Yaml
import GHC.Clock (getMonotonicTime)
import Numeric (showFFloat)
import Deriving.Aeson
import Hasql.Connection
import Hasql.Connection.Setting
import Prettyprinter
import Prettyprinter.Render.Terminal
import System.Directory
import System.Exit
import System.FilePath

--------------------------------------------------------------------------------
-- Options

data Command = Command
  { connSetting :: Setting,
    configFile :: FilePath,
    enableStatistics :: Bool,
    heartbeat :: Double,
    definitionTimeout :: Maybe Double,
    fresh :: Bool,
    resume :: Bool,
    logDefinitionTimes :: Bool
  }

--------------------------------------------------------------------------------

checkConfig :: FilePath -> IO ()
checkConfig file = do
  config <- loadConfigFile file
  void (Index.validate config (\_ doc -> print doc))
  putStrLn $ "Checked libraries: " <> show (length config.libraryConfigs)

status :: Setting -> IO ()
status setting = withConnect setting $ \conn -> indexStatus conn >>= traverse_ (putStrLn . T.unpack)

index :: Command -> IO ()
index Command {..} = do
  when (fresh && resume) $ die "--fresh and --resume are mutually exclusive"
  config <- (\c -> c {Index.definitionTimeout = definitionTimeout}) <$> loadConfigFile configFile
  withIndexLogger \logger -> do
    logReporter <- progressReporter logger logDefinitionTimes
    let emitHeartbeat msg = do
          logger ! #logName "progress" $ pretty msg
          logger ! defaults $ pretty msg
    withHeartbeat heartbeat emitHeartbeat \heartbeatReporter -> do
      let reporter event = logReporter event *> heartbeatReporter event
      logger ! #logName "progress" $ "Aegle embeds Agda" <+> pretty Index.agdaVersion
      let statsBuilder =
            if enableStatistics
              then Just <$> Foldl.generalize (Foldl.premap moduleContent statisticsBuilder)
              else pure Nothing
          skippedModules = Foldl.generalize $ Foldl.prefilter (isNothing . (.content)) Foldl.length
          logFailure (failure :: Index.IndexFailure) = do
            logger ! #logName "progress" $ pretty (displayException failure)
            throwIO failure

      (health, stats, skipped) <- handle logFailure $ withConnect connSetting \conn ->
        indexInto conn fresh config logger reporter do
          (,,) <$> newDbBuilder conn <*> statsBuilder <*> skippedModules

      unless fresh do
        logger ! defaults $ "Skipped" <+> pretty skipped <+> "modules that were already indexed"
      logHealth logger health
      traverse_ (JSON.encodeFile "stats.json") stats
      logger ! defaults $ "Indexing complete: final cleanup confirmed."

-- | Index the configured libraries into the database. The configuration is
-- checked before the database is changed. Returns only after the builder's
-- final step succeeded.
indexInto ::
  Connection ->
  -- | Discard the database content first
  Bool ->
  Index.Config ->
  Index.Logger ->
  Index.Reporter ->
  DbBuilder IO a ->
  IO a
indexInto conn fresh config logger reporter builder = do
  checked <- Index.validate config logger
  migrate conn
  let mode = if fresh then Fresh else ResumeAccepting (legacySettings config)
  indexed <- prepareBuild conn mode (indexSettings config)
  beginRun conn (Index.checkedLibraries checked)
  Index.runChecked checked (newStore conn) indexed reporter builder

newStore :: Connection -> Index.Store
newStore conn =
  Index.Store
    { loadMetadata = loadModuleMetadata conn,
      saveMetadata = saveModuleMetadata conn,
      libraryFinished = finishLibrary conn
    }

-- | Settings that affect every module. Module fingerprints capture the
-- effects of the library configuration.
indexSettings :: Index.Config -> T.Text
indexSettings config =
  T.pack $ show (Index.indexFormatVersion, Index.agdaVersion, config.definitionTimeout)

-- | The settings that earlier versions stored for this configuration or a
-- prefix of its library list. A change of format, Agda version or timeout
-- matches none of them.
legacySettings :: Index.Config -> [T.Text]
legacySettings config =
  [ T.pack $ show (Index.indexFormatVersion, Index.agdaVersion, config {Index.libraryConfigs = libs, Index.indexedModules = mempty})
  | libs <- inits config.libraryConfigs
  ]

-- | Write every event to @progress.log@, prefixed with the elapsed time, and
-- library boundaries to stderr. Definition timings go to @definitions.log@
-- only if requested.
progressReporter :: Logger -> Bool -> IO Index.Reporter
progressReporter logger logDefinitionTimes = do
  start <- getMonotonicTime
  pure \event -> do
    now <- getMonotonicTime
    let msg =
          brackets (pretty (showFFloat (Just 3) (now - start) "s"))
            <+> pretty (Index.renderEvent event)
    case event.step of
      Index.DefinitionTranslated {}
        | logDefinitionTimes -> logger ! #logName "definitions" $ msg
        | otherwise -> pure ()
      Index.LibraryStarted {} -> do
        logger ! #logName "progress" $ msg
        logger ! defaults $ msg
      Index.LibraryFinished {} -> do
        logger ! #logName "progress" $ msg
        logger ! defaults $ msg
      Index.DefinitionTimedOut {} -> do
        logger ! #logName "progress" $ msg
        logger ! defaults $ msg
      Index.DefinitionSkipped {} -> do
        logger ! #logName "progress" $ msg
        logger ! defaults $ msg
      _ -> logger ! #logName "progress" $ msg

--------------------------------------------------------------------------------
-- Load config

newtype RawConfig = RawConfig
  { libraries :: [RawLibraryConfig]
  }
  deriving stock (Generic)
  deriving (FromJSON) via Generically RawConfig

data RawLibraryConfig = RawLibraryConfig
  { path :: FilePath,
    transparentDefs :: TransparentDefMode,
    except :: Maybe (S.Set T.Text)
  }
  deriving stock (Generic)
  deriving
    (FromJSON)
    via CustomJSON '[FieldLabelModifier '[CamelToSnake]] RawLibraryConfig

data TransparentDefMode
  = None
  | Auto
  deriving stock (Generic)
  deriving
    (FromJSON)
    via CustomJSON '[ConstructorTagModifier '[CamelToSnake]] TransparentDefMode

loadConfigFile :: FilePath -> IO Index.Config
loadConfigFile configFile = do
  configFile' <- makeAbsolute configFile
  let configDir = takeDirectory configFile'
  rawConfig <- Yaml.decodeFileThrow @_ @RawConfig configFile'
  let libraryConfigs =
        rawConfig.libraries <&> \config -> do
          let path = resolvePath configDir config.path
              transparentDefPolicy = case (config.transparentDefs, config.except) of
                (None, _) -> Index.None
                (Auto, exc) -> Index.AllExcept $ fold exc
          Index.LibraryConfig {..}
  let definitionTimeout = Nothing
      indexedModules = mempty
  pure Index.Config {..}

resolvePath :: FilePath -> FilePath -> FilePath
resolvePath base path
  | isAbsolute path = normalise path
  | otherwise = normalise $ base </> path

--------------------------------------------------------------------------------
-- Log

logHealth :: Logger -> HealthCheck -> IO ()
logHealth logger HealthCheck {..} = do
  let danglingExportsOk = V.null danglingExports
  unless danglingExportsOk do
    logger ! defaults $ danglingExportsDoc danglingExports

  let healthy = danglingExportsOk
  when healthy do
    logger ! defaults $ annotate (color Green) "No problem found in DB"
  where
    danglingExportsDoc danglingExports =
      vsep
        $ ( annotate (color Yellow) do
              "WARNING: Dangling exports found (Total" <+> pretty (V.length danglingExports) <> ")"
          )
        : [ "・" <+> pretty exportAsQual <+> "→" <+> pretty canonicalName
          | DanglingExport {..} <- V.toList danglingExports
          ]

--------------------------------------------------------------------------------

orDie :: IO (Either String a) -> IO a
orDie m = m >>= either die pure

withConnect :: Setting -> (Connection -> IO r) -> IO r
withConnect connSetting =
  bracket (orDie $ first show <$> acquire [connSetting]) release
