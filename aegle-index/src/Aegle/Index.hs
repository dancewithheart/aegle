{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

module Aegle.Index
  ( index,
    validate,
    Config (..),
    LibraryConfig (..),
    TransparentDefPolicy (..),
    Logger,
    module Aegle.Index.Progress,
    IndexFailure (..),
    agdaVersion,
    indexFormatVersion,
  )
where

import Aegle.Core.Name qualified as Core
import Aegle.Database.Backend qualified as TS
import Aegle.Index.Dependencies
import Aegle.Index.Failure
import Aegle.Index.Progress
import Aegle.Index.Translate (runTransl)
import Aegle.Index.Translate.Name (translateTopLevelModuleName)
import Aegle.Index.Translate qualified as Transl
import Aegle.Index.Translate.Scope
import Aegle.Index.TransparentDefs
import Aegle.Index.Utils
import Aegle.Prelude
import Agda.Compiler.Backend hiding (None)
import Agda.Compiler.Common
import Agda.Interaction.FindFile
import Agda.Interaction.Imports
import Agda.Interaction.Library
import Agda.Interaction.Options
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Concrete qualified as C
import Agda.TypeChecking.Pretty
import Agda.Utils.FileName
import Agda.Utils.IO.Directory
import Agda.Utils.Impossible (__IMPOSSIBLE__)
import Agda.Utils.Maybe (ifJustM)
import Agda.Version qualified
import Control.Foldl qualified as Foldl
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Prettyprinter qualified as P
import Prettyprinter.Render.Terminal qualified as P
import System.Directory
import System.Mem (performMajorGC)
import GHC.Clock (getMonotonicTime)
import System.FilePath ((</>))
import System.FilePath.Find qualified as Find

--------------------------------------------------------------------------------
-- Config

data Config = Config
  { libraryConfigs :: [LibraryConfig],
    -- | Time limit for translating one definition, in seconds
    definitionTimeout :: Maybe Double,
    -- | Modules already indexed, with their fingerprints. They are not
    -- translated again if their fingerprint is unchanged.
    indexedModules :: M.Map TS.SourceModule T.Text
  }
  deriving stock (Show)

data LibraryConfig = LibraryConfig
  { transparentDefPolicy :: TransparentDefPolicy,
    path :: FilePath
  }
  deriving stock (Show)

--------------------------------------------------------------------------------
-- Logger

type Logger = "logName" :? T.Text -> P.Doc P.AnsiStyle -> IO ()

--------------------------------------------------------------------------------

-- TODO: make indexer an Agda backend when Agda supports --build-library for arbitrary backend

-- Entrypoint
index :: Config -> Logger -> Reporter -> TS.DbBuilder IO a -> IO a
index config logger reporter builder = do
  run <- validate config logger
  run config.indexedModules reporter builder

-- Check the complete library set before the caller mutates the database.
-- The returned action uses exactly the paths and policies we checked.
validate :: Config -> Logger -> IO (M.Map TS.SourceModule T.Text -> Reporter -> TS.DbBuilder IO a -> IO a)
validate config logger = do
  primLibConfig <- loadPrimLibConfig
  let libConfigs = primLibConfig : config.libraryConfigs
  checkDependencies logger libConfigs
  pure (runIndex config.definitionTimeout libConfigs logger)

runIndex :: Maybe Double -> [LibraryConfig] -> Logger -> M.Map TS.SourceModule T.Text -> Reporter -> TS.DbBuilder IO a -> IO a
runIndex definitionTimeout libConfigs logger indexedModules reporter builder = do
  -- each library is traversed twice for lower memory residency
  (transparentDefs, moduleOrigins) <-
    flip foldMap libConfigs \config -> foldLibrarySources reporter Collect config.path \_ ->
      (,)
        <$> collectTransparentDefs logger config.transparentDefPolicy
        <*> collectModuleOrigins
  builder <-
    foldM
      ( \builder libConfig -> foldLibrarySources reporter Translate libConfig.path \library -> do
          let reportStep = reporter . Event library Translate
              config = Transl.Config {..}
          Foldl.premapM (translate config indexedModules library) do
            Foldl.hoists liftIO (Foldl.duplicateM builder)
      )
      builder
      libConfigs
  extractM builder

-- | Version of the Agda library Aegle is built against. Interfaces are read
-- and written by this version, not by an external @agda@ executable.
agdaVersion :: String
agdaVersion = Agda.Version.version

-- | Fail if a configured library depends on an unconfigured one or two
-- libraries define the same module, and warn if
-- Agda would load a dependency from a different location than configured.
checkDependencies :: Logger -> [LibraryConfig] -> IO ()
checkDependencies logger libConfigs = do
  (libFiles, installed) <- readLibraryFiles $ map (.path) libConfigs
  case missingDependencies libFiles of
    [] -> pure ()
    missing -> throwIO $ MissingDependencies missing
  modules <- for libFiles \lib -> (lib._libName,) <$> libraryModules lib
  case duplicateModules modules of
    [] -> pure ()
    dups -> throwIO $ DuplicateModules dups
  for_ (dependencyMismatches libFiles installed) \m ->
    logger ! defaults $
      P.annotate (P.color P.Yellow) "WARNING:"
        P.<+> P.pretty (prettyShow m.dependent)
        P.<+> "depends on"
        P.<+> P.pretty (prettyShow m.dependency)
        P.<> ", which Agda loads from"
        P.<+> P.pretty m.resolved
        P.<+> "but the configuration indexes"
        P.<+> P.pretty m.configured

loadPrimLibConfig :: IO LibraryConfig
loadPrimLibConfig = do
  path <- filePath <$> getPrimitiveLibDir
  let transparentDefPolicy = AllExcept mempty
  pure LibraryConfig {..}

--------------------------------------------------------------------------------
-- Module provenance

-- FIXME: false assumption: module name uniquely determins library name
collectModuleOrigins :: Foldl.FoldM TCM Source [(ModuleName, LibName)]
collectModuleOrigins = flip foldMapM pure \src ->
  if importOnly src
    then pure mempty
    else withModuleInfo src \modInfo -> do
    -- cubical is not yet supported
    ifJustM (useTC (stPragmaOptions . lensOptCubical)) (\_ -> pure mempty) do
      let modName = modInfo.miInterface.iModuleName
          libName = case src.srcProjectLibs of
            [libFile] -> libFile._libName
            _ -> error "TODO: collectModuleOrigins"
      pure [(modName, libName)]

--------------------------------------------------------------------------------
-- Transparent definitions

collectTransparentDefs ::
  Logger ->
  TransparentDefPolicy ->
  Foldl.FoldM TCM Source (S.Set QName)
collectTransparentDefs logger = \case
  None -> mempty
  AllExcept opaques ->
    foldMapM (decideAllTransparency logger opaques) \(transps, excluded) -> do
      let unmatched = opaques S.\\ S.map (T.pack . prettyShow) excluded
      unless (S.null unmatched) do
        aegleWarning
          $ vsep ["Unmatched exclusions found", prettyList_ (pretty <$> S.toList unmatched)]
      pure transps

decideAllTransparency ::
  Logger ->
  OpaqueDefNames ->
  Source ->
  TCM (S.Set QName, S.Set QName)
decideAllTransparency logger opaques src
  | importOnly src = pure mempty
  | otherwise = withModuleInfo src \modInfo -> do
  -- cubical is not yet supported
  ifJustM (useTC (stPragmaOptions . lensOptCubical)) (\_ -> pure mempty) do
    -- TODO: share pubNames with decideNameOriginFold?
    let pubNames = collectPublicNames modInfo.miInterface.iInsideScope
    flip foldMap pubNames \pubName -> do
      def <- getConstInfo pubName
      let modName = T.pack $ prettyShow modInfo.miInterface.iTopLevelModuleName
          name = T.pack $ prettyShow pubName
      decideTransparency opaques def >>= \case
        Right () -> do
          liftIO $ logTransp modName name
          pure $! S.singleton pubName // mempty
        Left reason -> do
          liftIO $ logOpaque modName name reason
          let excluded = case reason of
                ExcludedByConfig -> S.singleton pubName
                _ -> mempty
          pure (mempty, excluded)
  where
    logTransp modName name =
      logger ! #logName "transp" $
        P.pretty modName P.<+> P.pretty name P.<+> P.colon P.<+> "transparent"

    logOpaque modName name reason =
      logger
        ! #logName "transp"
        $ ( P.pretty modName
              P.<+> P.pretty name
              P.<+> P.colon
              P.<+> "opaque"
              P.<+> P.parens
                ( case reason of
                    NotFunction -> "not a function"
                    ProjectionLike -> "projection-like"
                    HasLocalDefs {} -> "has local definitions"
                    PatternMatching -> "pattern-matching"
                    NoReturnSort -> "no return sort"
                    ExcludedByConfig -> "by config"
                    TerminationNotVerified -> "termination not verified"
                )
          )

--------------------------------------------------------------------------------
-- Translation

-- | Translate a module unless it is already indexed with the same fingerprint.
translate ::
  Transl.Config ->
  M.Map TS.SourceModule T.Text ->
  -- | Library name
  T.Text ->
  Source ->
  TCM TS.ModuleFragment
translate config indexed library src
  | importOnly src = pure (importOnlyFragment library src indexed)
  | otherwise = withModuleInfo src \modInfo -> runTransl config do
  let iface = modInfo.miInterface
      fingerprint = moduleFingerprint iface
      source =
        TS.SourceModule (Core.LibName library) (translateTopLevelModuleName iface.iTopLevelModuleName)
  content <-
    if M.lookup source indexed == Just fingerprint
      then pure Nothing
      else -- cubical is not yet supported
        ifJustM (useTC (stPragmaOptions . lensOptCubical)) (\_ -> pure $ Just mempty) do
          Just <$> translateScope iface.iInsideScope
  pure TS.ModuleFragment {..}

-- | Version of the translation. Increase it whenever a change to Aegle can
-- change the database content produced for an unchanged module.
indexFormatVersion :: Int
indexFormatVersion = 1

-- | A file of bare @import@s has no definitions and no interface. Recording it
-- keeps the module in the index. A later definition changes this fingerprint.
importOnlyFragment :: T.Text -> Source -> M.Map TS.SourceModule T.Text -> TS.ModuleFragment
importOnlyFragment library src indexed =
  TS.ModuleFragment
    { source,
      fingerprint,
      content =
        if M.lookup source indexed == Just fingerprint
          then Nothing
          else Just mempty
    }
  where
    source =
      TS.SourceModule
        (Core.LibName library)
        (translateTopLevelModuleName src.srcModuleName)
    fingerprint = importOnlyFingerprint

importOnlyFingerprint :: T.Text
importOnlyFingerprint =
  T.intercalate
    ";"
    [ "format " <> T.pack (show indexFormatVersion),
      "agda " <> T.pack agdaVersion,
      "import-only"
    ]

-- | True when every declaration is a bare @import@. @open import@ can
-- re-export, so it is typechecked. The file's own @module@ wrapper is opened
-- first; OPTIONS pragmas live in 'C.modPragmas' and do not count.
importOnly :: Source -> Bool
importOnly src = case body of
  [] -> False
  ds -> all bareImport ds
  where
    body = case C.modDecls src.srcModule of
      [C.Module _ _ _ _ ds] -> ds
      ds -> ds
    bareImport (C.Import C.DontOpen _ _ _ _) = True
    bareImport _ = False

-- | Agda's full interface hash covers the module source and, transitively,
-- the hashes of all imported modules.
moduleFingerprint :: Interface -> T.Text
moduleFingerprint iface =
  T.intercalate
    ";"
    [ "format " <> T.pack (show indexFormatVersion),
      "agda " <> T.pack agdaVersion,
      "interface " <> T.pack (show (iFullHash iface))
    ]

--------------------------------------------------------------------------------
-- Utils

-- | Fold over the source files of a library, reporting progress and
-- annotating failures with the library, phase and source file. The fold is
-- given the library name.
foldLibrarySources ::
  Reporter ->
  Phase ->
  FilePath ->
  (T.Text -> Foldl.FoldM TCM Source r) ->
  IO r
foldLibrarySources reporter phase libPath mkFold = withCurrentDirectory libPath do
  (Right (_, opts), _) <- pure $ runOptM $ parseBackendOptions [] [] defaultOptions
  runTCMTop' do
    setCommandLineOptions =<< addTrustedExecutables opts
    AgdaLibFile {_libName = libName, _libIncludes = paths, _libPragmas = libOpts} <-
      libToTCM (getAgdaLibFile libPath) >>= \case
        [file] -> pure file
        [] -> aegleError "No libraries found to index"
        _ -> __IMPOSSIBLE__
    let library = T.pack $ prettyShow libName
        report = liftIO . reporter . Event library phase
    checkAndSetOptionsFromPragma libOpts
    importPrimitiveModules
    -- One import closure is already about 3.5 GiB. Restoring this state and
    -- collecting before every file keeps the next load from allocating a
    -- second copy under @-M8g@.
    baseline <- getTC

    files <-
      liftIO $ sort . map Find.infoPath <$> do
        foldMap (findWithInfo (pure True) (hasAgdaExtension <$> Find.filePath)) paths

    let total = length files
        reportModule :: (Int, FilePath) -> (Source -> TCM a) -> TCM a
        reportModule (i, file) act = do
          putTC baseline
          liftIO performMajorGC
          withModuleContext library phase (libPath </> file) do
            report $ ModuleStarted i total file
            start <- liftIO getMonotonicTime
            src <- parseFile file
            result <- act src
            end <- liftIO getMonotonicTime
            let elapsed = end - start
            report $
              if importOnly src
                then ModuleSkipped i total file elapsed
                else ModuleFinished i total file elapsed
            pure result
    start <- liftIO getMonotonicTime
    report $ LibraryStarted total
    result <- case mkFold library of
      Foldl.FoldM step begin done ->
        Foldl.foldM
          (Foldl.FoldM (\acc src -> reportModule src (step acc)) begin done)
          (zip [1 ..] files)
    end <- liftIO getMonotonicTime
    report $ LibraryFinished total (end - start)
    pure result

parseFile :: FilePath -> TCM Source
parseFile file = do
  path <- liftIO $ absolute file
  sf <- srcFromPath path
  parseSource sf

withModuleInfo :: Source -> (ModuleInfo -> TCM r) -> TCM r
withModuleInfo src act = do
  let modName = src.srcModuleName
  withCurrentModule noModuleName do
    withTopLevelModule modName do
      modInfo <- getNonMainModuleInfo modName (Just src)
      setInterface modInfo.miInterface
      act modInfo

extractM :: (Monad m) => Foldl.FoldM m a r -> m r
extractM (Foldl.FoldM _ begin done) = begin >>= done

foldMapM :: (Monad m, Monoid w) => (a -> m w) -> (w -> m b) -> Foldl.FoldM m a b
foldMapM f g = Foldl.FoldM (\acc x -> (acc <>) <$!> f x) (pure mempty) g
