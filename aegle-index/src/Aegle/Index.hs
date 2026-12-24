{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

module Aegle.Index
  ( index,
    validate,
    Checked,
    checkedLibraries,
    runChecked,
    runSelected,
    Config (..),
    LibraryConfig (..),
    TransparentDefPolicy (..),
    Logger,
    module Aegle.Index.Progress,
    module Aegle.Index.Store,
    IndexFailure (..),
    agdaVersion,
    indexFormatVersion,
  )
where

import Aegle.Core.Name qualified as Core
import Aegle.Database.Backend qualified as TS
import Aegle.Index.Dependencies
import Aegle.Index.Failure
import Aegle.Index.Metadata
import Aegle.Index.Progress
import Aegle.Index.Store
import Aegle.Index.Translate (runTransl, topLevelModuleOf)
import Aegle.Index.Translate.Name (translateTopLevelModuleName)
import Aegle.Index.Translate qualified as Transl
import Aegle.Index.Translate.Scope
import Aegle.Index.TransparentDefs
import Aegle.Index.Utils
import Aegle.Prelude
import Agda.Compiler.Backend hiding (None, (^.))
import Agda.Compiler.Common
import Agda.Interaction.Imports
import Agda.Interaction.Library
import Agda.Interaction.Options
import Agda.Interaction.Response (Response_boot (..))
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Concrete qualified as C
import Agda.Utils.DocTree (treeToTextNoAnn)
import Agda.Utils.FileName
import Agda.Utils.Hash (Hash, combineHashes, hashText, hashTextFile)
import Agda.Utils.Impossible (__IMPOSSIBLE__)
import Agda.Utils.Maybe (ifJustM)
import Agda.Version qualified
import Control.Exception (AsyncException (HeapOverflow), catch, try)
import Control.Foldl qualified as Foldl
import Data.HashMap.Strict qualified as HM
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.IORef
import Data.Word (Word64)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import Data.Text.Lazy qualified as TL
import GHC.RTS.Flags (getGCFlags, maxHeapSize)
import GHC.Stats
import Prettyprinter qualified as P
import Prettyprinter.Render.Terminal qualified as P
import System.Directory
import System.Mem (performMajorGC)
import System.Timeout (timeout)
import GHC.Clock (getMonotonicTime)

--------------------------------------------------------------------------------
-- Config

data Config = Config
  { libraryConfigs :: [LibraryConfig],
    -- | Time limit for translating one definition, in seconds
    definitionTimeout :: Maybe Double,
    -- | Time limit for loading or translating one module, in seconds. The
    -- modules it imports from the configuration are loaded before it and do
    -- not count.
    moduleTimeout :: Maybe Double,
    -- | Load up-to-date interfaces only and never type-check, except the
    -- builtins.
    interfaceOnly :: Bool,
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
  checked <- validate config logger
  runChecked checked noStore config.indexedModules reporter builder

-- | A configuration whose libraries have been checked.
data Checked = Checked
  { -- | In dependency order.
    libraries :: [Library],
    -- | Agda loads some dependency from outside the configuration, so hashes
    -- of configured sources do not describe what is loaded.
    reusable :: Bool,
    definitionTimeout :: Maybe Double,
    moduleTimeout :: Maybe Double,
    interfaceOnly :: Bool,
    logger :: Logger
  }

data Library = Library
  { libName :: LibName,
    directory :: FilePath,
    policy :: TransparentDefPolicy,
    agdaLibHash :: Hash,
    modules :: [ModuleFile]
  }

data ModuleFile = ModuleFile
  { moduleName :: T.Text,
    file :: FilePath,
    hash :: Hash
  }

checkedLibraries :: Checked -> [Core.LibName]
checkedLibraries checked = map coreLibName checked.libraries

coreLibName :: Library -> Core.LibName
coreLibName lib = Core.LibName (T.pack (prettyShow lib.libName))

sourceModule :: Library -> ModuleFile -> TS.SourceModule
sourceModule lib m = TS.SourceModule (coreLibName lib) (Core.ModuleName m.moduleName)

-- | Check the complete library set before the caller mutates the database.
-- 'runChecked' uses exactly the paths, policies and source hashes read here.
validate :: Config -> Logger -> IO Checked
validate config logger = do
  primLibConfig <- loadPrimLibConfig
  let libConfigs = primLibConfig : config.libraryConfigs
  (libFiles, mismatches) <- checkDependencies logger libConfigs
  libraries <- for (zip libConfigs libFiles) \(libConfig, lib) -> do
    files <- libraryFiles lib
    modules <- for (sortOn snd files) \(name, file) -> do
      hash <- hashTextFile (mkAbsolute file)
      pure ModuleFile {moduleName = T.pack name, ..}
    agdaLibHash <- hashText . TL.fromStrict <$> TIO.readFile lib._libFile
    pure
      ( lib,
        Library
          { libName = lib._libName,
            directory = libConfig.path,
            policy = libConfig.transparentDefPolicy,
            ..
          }
      )
  pure
    Checked
      { libraries = dependencyOrder libraries,
        reusable = null mismatches,
        definitionTimeout = config.definitionTimeout,
        moduleTimeout = config.moduleTimeout,
        interfaceOnly = config.interfaceOnly,
        logger
      }

-- | Order libraries so that each follows the libraries it depends on,
-- otherwise keeping the configured order. The builtins come first.
dependencyOrder :: [(AgdaLibFile, Library)] -> [Library]
dependencyOrder [] = []
dependencyOrder (builtins : libs) = snd builtins : go libs
  where
    go [] = []
    go pending = case partition ready pending of
      (first : others, blocked) -> snd first : go (others ++ blocked)
      -- a dependency cycle: Agda reports it when it matters
      ([], _) -> map snd pending
      where
        ready (lib, _) =
          all (\dep -> null (findLib' (._libName) dep (map fst pending))) lib._libDepends

-- | Version of the Agda library Aegle is built against. Interfaces are read
-- and written by this version, not by an external @agda@ executable.
agdaVersion :: String
agdaVersion = Agda.Version.version

-- | Fail if a configured library depends on an unconfigured one or two
-- libraries define the same module, and warn if
-- Agda would load a dependency from a different location than configured.
checkDependencies :: Logger -> [LibraryConfig] -> IO ([AgdaLibFile], [DependencyMismatch])
checkDependencies logger libConfigs = do
  (libFiles, installed) <- readLibraryFiles $ map (.path) libConfigs
  case missingDependencies libFiles of
    [] -> pure ()
    missing -> throwIO $ MissingDependencies missing
  modules <- for libFiles \lib -> (lib._libName,) <$> libraryModules lib
  case duplicateModules modules of
    [] -> pure ()
    dups -> throwIO $ DuplicateModules dups
  let mismatches = dependencyMismatches libFiles installed
  for_ mismatches \m ->
    logger ! defaults $
      P.annotate (P.color P.Yellow) "WARNING:"
        P.<+> P.pretty (prettyShow m.dependent)
        P.<+> "depends on"
        P.<+> P.pretty (prettyShow m.dependency)
        P.<> ", which Agda loads from"
        P.<+> P.pretty m.resolved
        P.<+> "but the configuration indexes"
        P.<+> P.pretty m.configured
        P.<> ". Every module is indexed again."
  pure (libFiles, mismatches)

loadPrimLibConfig :: IO LibraryConfig
loadPrimLibConfig = do
  path <- filePath <$> getPrimitiveLibDir
  let transparentDefPolicy = AllExcept mempty
  pure LibraryConfig {..}

--------------------------------------------------------------------------------
-- Driver

-- | State of one indexing run.
data Run = Run
  { checked :: Checked,
    store :: Store,
    reporter :: Reporter,
    -- | Hashes and rows of the current sources.
    graph :: IORef Graph,
    keys :: IORef (M.Map T.Text Hash),
    -- | Transparent definitions of all current records, by home module.
    transparent :: IORef (M.Map T.Text (S.Set TransparentKey)),
    -- | Fingerprints of the modules in the database.
    indexed :: IORef (M.Map TS.SourceModule T.Text),
    -- | Modules that could not be loaded in this run. Their importers are
    -- not tried.
    broken :: IORef (S.Set T.Text),
    -- | Modules whose translation failed in this run.
    untranslated :: IORef (S.Set T.Text),
    -- | Every configured top-level module.
    files :: M.Map T.Text (Library, ModuleFile),
    -- | The library of every indexed top-level module.
    origins :: M.Map T.Text LibName,
    agda :: AgdaSession
  }

-- | Index the libraries one at a time: collect each library, then translate
-- it. Modules whose sources, imports and transparent definitions are
-- unchanged are not loaded. A final pass translates again the modules of
-- earlier libraries in which a later library made a definition transparent.
runChecked ::
  Checked ->
  Store ->
  -- | Fingerprints of the modules already in the database.
  M.Map TS.SourceModule T.Text ->
  Reporter ->
  TS.DbBuilder IO a ->
  IO a
runChecked checked store indexedModules reporter (Foldl.FoldM step begin done) = do
  run <- newRun checked store indexedModules reporter
  acc <- newIORef =<< begin
  let emit fragment = readIORef acc >>= \a -> step a fragment >>= writeIORef acc
  for_ checked.libraries \lib -> do
    collectLibrary run lib
    translateLibrary run emit True lib
    run.store.libraryFinished (coreLibName lib) (map (sourceModule lib) lib.modules)
  -- the last library cannot have been translated too early
  for_ (drop 1 (reverse checked.libraries)) (translateLibrary run emit False)
  done =<< readIORef acc

-- | Index the given modules only, together with their imports that are not in
-- the database. Nothing else is changed: data of other modules stays, also if
-- their sources differ from the indexed ones, and problems are only reported.
--
-- If all sources agree with those of a later complete run, that run finds the
-- same fingerprints and does not load the modules again.
runSelected ::
  Checked ->
  Store ->
  M.Map TS.SourceModule T.Text ->
  Reporter ->
  TS.DbBuilder IO a ->
  -- | Names of top-level modules
  [T.Text] ->
  IO a
runSelected checked store indexedModules reporter (Foldl.FoldM step begin done) requested = do
  run <- newRun checked readOnly indexedModules reporter
  -- A record is used if the module itself is unchanged, since transparency is a
  -- property of the definition. A complete run also compares the imports.
  (.rows) <$> readIORef run.graph >>= traverse_ (traverse_ (addTransparent run) . (.collected))
  stored <- (.rows) <$> readIORef run.graph
  -- The same source is not loaded again, also if its imports have changed.
  let unchanged m = m `S.member` known && isJust ((.collected) =<< M.lookup m stored)
      (present, new) = partition unchanged requested
  for_ present \m -> for_ (M.lookup m run.files) \(lib, file) ->
    reporter (Event (libraryText lib) Translate (ModuleCached 1 1 file.file))
  wanted <- withImports run S.empty new
  let selected = run {store = readOnly {saveMetadata = \m row -> when (coerce m.moduleName `S.member` wanted) $ store.saveMetadata m row}}
  acc <- newIORef =<< begin
  let emit fragment = readIORef acc >>= \a -> step a fragment >>= writeIORef acc
  for_ checked.libraries \lib -> do
    let part = lib {modules = [m | m <- lib.modules, m.moduleName `S.member` wanted]}
    unless (null part.modules) do
      collectLibrary selected part
      translateLibrary selected emit True part
  done =<< readIORef acc
  where
    readOnly = noStore {loadMetadata = store.loadMetadata}
    known = S.fromList [coerce m.moduleName :: T.Text | m <- M.keys indexedModules]
    withImports run seen = \case
      [] -> pure seen
      m : ms
        | m `S.member` seen -> withImports run seen ms
        | Just (lib, file) <- M.lookup m run.files -> do
            imports <- inLibrary run lib $ (importedModules <$> parseFile file.file) `catchError` \_ -> pure []
            withImports run (S.insert m seen) (filter (`S.notMember` known) imports <> ms)
        | otherwise -> withImports run seen ms

newRun :: Checked -> Store -> M.Map TS.SourceModule T.Text -> Reporter -> IO Run
newRun checked store indexedModules reporter = do
  stored <- if checked.reusable then store.loadMetadata else pure mempty
  let sources = [(lib, m) | lib <- checked.libraries, m <- lib.modules]
      nodes =
        M.fromList
          [ ( m.moduleName,
              combineHashes
                [ hashShown (indexFormatVersion, agdaVersion, coreLibName lib, m.moduleName),
                  lib.agdaLibHash,
                  m.hash
                ]
            )
          | (lib, m) <- sources
          ]
      rows =
        M.fromList
          [ (m.moduleName, row)
          | (lib, m) <- sources,
            Just row <- [decodeRow =<< M.lookup (sourceModule lib m) stored],
            row.sourceHash == m.hash
          ]
  graph <- newIORef Graph {nodes, rows}
  keys <- newIORef mempty
  transparent <- newIORef mempty
  indexed <- newIORef (if checked.reusable then indexedModules else mempty)
  agda <- newAgdaSession
  broken <- newIORef mempty
  untranslated <- newIORef mempty
  let run =
        Run
          { store = if checked.reusable then store else store {saveMetadata = \_ _ -> pure ()},
            origins =
              M.fromList
                [ (m.moduleName, lib.libName)
                | (lib, m) <- sources,
                  maybe True (not . (.cubical)) ((.collected) =<< M.lookup m.moduleName rows)
                ],
            files = M.fromList [(m.moduleName, (lib, m)) | (lib, m) <- sources],
            ..
          }
  for_ sources \(lib, m) ->
    currentRecord run lib m >>= traverse_ (addTransparent run)
  pure run

moduleKey :: Run -> T.Text -> IO (Maybe Hash)
moduleKey run m = do
  graph <- readIORef run.graph
  memo <- readIORef run.keys
  let (key, memo') = closureKey graph memo m
  writeIORef run.keys memo'
  pure key

-- | The stored collection result of a module, if it is still current.
currentRecord :: Run -> Library -> ModuleFile -> IO (Maybe Collected)
currentRecord run lib m = do
  graph <- readIORef run.graph
  key <- moduleKey run m.moduleName
  pure do
    record <- (.collected) =<< M.lookup m.moduleName graph.rows
    -- a file of bare imports is never loaded, so only its source matters
    unless record.importOnly do
      stamp <- stampOf (hashShown lib.policy) <$> key
      guard (record.stamp == stamp)
    pure record

addTransparent :: Run -> Collected -> IO ()
addTransparent run record =
  modifyIORef' run.transparent \transparent ->
    foldl'
      (\t k -> M.insertWith S.union k.home (S.singleton k) t)
      transparent
      (S.toList record.transparent)

saveRow :: Run -> TS.SourceModule -> Row -> IO ()
saveRow run key row = do
  modifyIORef' run.graph \Graph {..} ->
    Graph {rows = M.insert (coerce key.moduleName) row rows, ..}
  run.store.saveMetadata key (encodeRow row) `catch` (throwIO . StoreFailure)

--------------------------------------------------------------------------------
-- Collection

collectLibrary :: Run -> Library -> IO ()
collectLibrary run lib = withLibraryEvents run lib Collect (length lib.modules) \report -> do
  let total = length lib.modules
  run.store.libraryStarted (coreLibName lib)
  ordered <- importOrder run lib
  for_ (zip [1 ..] ordered) \(i, (m, imports)) ->
    currentRecord run lib m >>= \case
      Just _ -> report $ ModuleCached i total m.file
      Nothing -> do
        broken <- readIORef run.broken
        outcome <- case filter (`S.member` broken) imports of
          [] -> do
            report $ ModuleStarted i total m.file
            start <- getMonotonicTime
            guarded run Collect (collectModule run lib m) >>= \case
              Left problem -> pure (Just problem)
              Right record -> do
                end <- getMonotonicTime
                report $
                  if record.importOnly
                    then ModuleSkipped i total m.file (end - start)
                    else ModuleFinished i total m.file (end - start)
                pure Nothing
          blockers ->
            pure $ Just Problem {kind = Blocked, phase = Collect, detail = "imports " <> T.intercalate ", " blockers}
        for_ outcome \problem -> do
          modifyIORef' run.broken (S.insert m.moduleName)
          run.store.saveProblem (sourceModule lib m) problem
          report $ ModuleIncomplete i total m.file problem
  records <- for lib.modules (currentRecord run lib)
  case lib.policy of
    AllExcept opaques -> do
      let unmatched = opaques S.\\ foldMap (.excluded) (catMaybes records)
      unless (S.null unmatched) $
        run.checked.logger ! defaults $
          P.annotate (P.color P.Yellow) "WARNING:"
            P.<+> "Unmatched exclusions found:"
            P.<+> P.pretty (T.intercalate ", " (S.toList unmatched))
    None -> pure ()

-- | The modules of a library, each after the modules of the library that it
-- imports, with all their imports. Only modules without a current record are
-- parsed.
importOrder :: Run -> Library -> IO [(ModuleFile, [T.Text])]
importOrder run lib = do
  rows <- (.rows) <$> readIORef run.graph
  let unknown = [m | m <- lib.modules, M.notMember m.moduleName rows]
  parsed <-
    if null unknown
      then pure mempty
      else inLibrary run lib do
        fmap M.fromList $ for unknown \m ->
          -- a file that does not parse fails when it is collected
          (m.moduleName,) <$> (importedModules <$> parseFile m.file) `catchError` \_ -> pure []
  let importsOf m =
        maybe (M.findWithDefault [] m.moduleName parsed) (.imports) (M.lookup m.moduleName rows)
  pure $
    concatMap flattenSCC $
      stronglyConnComp [((m, imports), m.moduleName, imports) | m <- lib.modules, let imports = importsOf m]

-- | Load or translate one module. Its failure, timeout or heap exhaustion is
-- returned, so that the run can continue. Database errors are thrown.
guarded :: Run -> Phase -> IO a -> IO (Either Problem a)
guarded run phase act =
  try limited >>= \case
    Right (Just a) -> pure (Right a)
    Right Nothing -> problem TimedOut "exceeded the module time limit"
    Left e
      | Just (failure :: IndexFailure) <- fromException e ->
          problem Failed $ maybe "" (<> ": ") failure.definition <> T.take 2000 failure.cause
      | Just (NeedsTypeChecking name) <- fromException e ->
          problem NoInterface $ "no up-to-date interface for " <> name
      | Just HeapOverflow <- fromException e -> do
          -- Do not try the module again in this process: a second overflow
          -- has ended the process instead of raising an exception.
          resetAgdaSession run.agda
          performMajorGC
          problem Failed "heap limit exceeded"
      | otherwise -> throwIO e
  where
    limited = case run.checked.moduleTimeout of
      Nothing -> Just <$> act
      Just secs -> timeout (round (secs * 1e6)) act
    problem kind detail = pure $ Left Problem {..}

-- | Load a module, decide the transparency of its public names and save its
-- record, together with the imports of every module loaded on the way.
collectModule :: Run -> Library -> ModuleFile -> IO Collected
collectModule run lib m = inLibrary run lib do
  withModuleContext (libraryText lib) Collect m.file do
    src <- parseFile m.file
    (cubical, decided, imports) <-
      if isImportOnly src
        then pure (False, mempty, importedModules src)
        else do
          (cubical, decided) <- withModuleInfo src \modInfo -> do
            -- cubical is not yet supported
            cubical <- isJust <$> useTC (stPragmaOptions . lensOptCubical)
            decided <-
              if cubical
                then pure mempty
                else case lib.policy of
                  None -> pure mempty
                  AllExcept opaques -> decideAllTransparency run.checked.logger opaques modInfo
            pure (cubical, decided)
          saveVisitedImports run
          graph <- liftIO $ readIORef run.graph
          imports <- case M.lookup m.moduleName graph.rows of
            Just row -> pure row.imports
            Nothing -> aegleError $ pure "the loaded module was not recorded"
          pure (cubical, decided, imports)
    -- keep imports already recorded, so that stamps computed from them stay valid
    known <- liftIO $ M.lookup m.moduleName . (.rows) <$> readIORef run.graph
    let (transparentNames, excluded) = decided
    let transparent = map (transparentKey run) (S.toList transparentNames)
    liftIO do
      let row collected =
            Row {sourceHash = m.hash, imports = maybe imports (.imports) known, collected}
      -- the imports are needed for the stamp
      modifyIORef' run.graph \Graph {..} ->
        Graph {rows = M.insert m.moduleName (row Nothing) rows, ..}
      key <- moduleKey run m.moduleName
      let record =
            Collected
              { stamp = maybe 0 (stampOf (hashShown lib.policy)) key,
                cubical,
                importOnly = isImportOnly src,
                transparent = S.fromList (catMaybes transparent),
                excluded = S.map (T.pack . prettyShow) excluded
              }
      saveRow run (sourceModule lib m) (row (Just record))
      addTransparent run record
      pure record

-- | Record the imports of every loaded module that has no current row.
saveVisitedImports :: Run -> TCM ()
saveVisitedImports run = do
  visited <- getVisitedModules
  for_ (M.toList visited) \(top, info) -> do
    let name = coerce (translateTopLevelModuleName top)
        iface = info.miInterface
    graph <- liftIO $ readIORef run.graph
    unless (M.member name graph.rows) $
      for_ (M.lookup name run.files) \(lib, m) -> do
        unless (iSourceHash iface == m.hash) $
          aegleError $
            pure "a source file changed during indexing; run the indexer again"
        liftIO $
          saveRow run (sourceModule lib m) $
            Row
              { sourceHash = m.hash,
                imports = [coerce (translateTopLevelModuleName i) | (i, _) <- iImportedModules iface],
                collected = Nothing
              }

transparentKey :: Run -> QName -> Maybe TransparentKey
transparentKey run q = do
  (home, _) <- topLevelModuleOf run.files (qnameModule q)
  pure TransparentKey {home, nameId = T.pack (show (nameId (qnameName q)))}

libraryText :: Library -> T.Text
libraryText lib = T.pack (prettyShow lib.libName)

--------------------------------------------------------------------------------
-- Transparent definitions

-- | The transparent and the excluded public names of the loaded module.
decideAllTransparency ::
  Logger ->
  OpaqueDefNames ->
  ModuleInfo ->
  TCM (S.Set QName, S.Set QName)
decideAllTransparency logger opaques modInfo = do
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

translateLibrary :: Run -> (TS.ModuleFragment -> IO ()) -> Bool -> Library -> IO ()
translateLibrary run emit firstPass lib = do
  graph <- readIORef run.graph
  transparent <- readIORef run.transparent
  indexed <- readIORef run.indexed
  planned <- for lib.modules \m -> do
    record <- currentRecord run lib m
    key <- moduleKey run m.moduleName
    let fingerprint = case (record, key) of
          (Just r, _) | r.importOnly -> Just importOnlyFingerprint
          (_, Just k) ->
            Just (keyFingerprint run.checked.reusable (fingerprintOf graph transparent m.moduleName k))
          _ -> Nothing
        current = isJust fingerprint && M.lookup (sourceModule lib m) indexed == fingerprint
    pure (m, record, fromMaybe "uncached" fingerprint, current)
  broken <- readIORef run.broken
  untranslated <- readIORef run.untranslated
  let unavailable (m, _, _, _) = m.moduleName `S.member` broken || m.moduleName `S.member` untranslated
      send m fingerprint content =
        withBuilderContext (libraryText lib) Translate m.file $
          emit TS.ModuleFragment {source = sourceModule lib m, fingerprint, content}
  -- keep the data of an earlier run for modules that cannot be indexed now
  when firstPass $
    for_ (filter unavailable planned) \(m, _, fingerprint, _) -> send m fingerprint Nothing
  -- the second pass visits only what changed, and reports nothing otherwise
  let visited =
        [p | p@(_, _, _, current) <- planned, not (unavailable p), firstPass || not current]
      total = length visited
  unless (not firstPass && total == 0) $
    withLibraryEvents run lib Translate total \report ->
      for_ (zip [1 ..] visited) \(i, (m, record, fingerprint, current)) ->
        if current
          then do
            report $ ModuleCached i total m.file
            send m fingerprint Nothing
          else do
            report $ ModuleStarted i total m.file
            start <- getMonotonicTime
            let skipped = maybe False (.importOnly) record
            translated <-
              if skipped || maybe False (.cubical) record
                then pure (Right mempty)
                else guarded run Translate (translateModule run lib m report)
            case translated of
              Left problem -> do
                modifyIORef' run.untranslated (S.insert m.moduleName)
                run.store.saveProblem (sourceModule lib m) problem
                send m fingerprint Nothing
                report $ ModuleIncomplete i total m.file problem
              Right content -> do
                send m fingerprint (Just content)
                modifyIORef' run.indexed (M.insert (sourceModule lib m) fingerprint)
                end <- getMonotonicTime
                report $
                  if skipped
                    then ModuleSkipped i total m.file (end - start)
                    else ModuleFinished i total m.file (end - start)

translateModule :: Run -> Library -> ModuleFile -> (Step -> IO ()) -> IO TS.LibraryFragment
translateModule run lib m reportStep = inLibrary run lib do
  withModuleContext (libraryText lib) Translate m.file do
    src <- parseFile m.file
    withModuleInfo src \modInfo -> do
      transparentDefs <- visibleTransparentDefs run
      let config =
            Transl.Config
              { transparentDefs,
                moduleOrigins = run.origins,
                reportStep,
                definitionTimeout = run.checked.definitionTimeout
              }
      runTransl config do
        -- cubical is not yet supported
        ifJustM (useTC (stPragmaOptions . lensOptCubical)) (\_ -> pure mempty) do
          translateScope modInfo.miInterface.iInsideScope

-- | The loaded definitions that are transparent.
visibleTransparentDefs :: Run -> TCM (S.Set QName)
visibleTransparentDefs run = do
  transparent <- liftIO $ readIORef run.transparent
  imported <- useTC stImports
  local <- getSignature
  let defs = HM.toList (imported ^. sigDefinitions) ++ HM.toList (local ^. sigDefinitions)
  pure $
    S.fromList
      [ q
      | (q, def) <- defs,
        FunctionDefn {} <- [def.theDef],
        Just key <- [transparentKey run q],
        key `S.member` M.findWithDefault mempty key.home transparent
      ]

-- | Version of the translation. Increase it whenever a change to Aegle can
-- change the database content produced for an unchanged module.
indexFormatVersion :: Int
indexFormatVersion = 1

-- | A fingerprint marked @uncached@ never equals one of a later run that may
-- reuse fingerprints.
keyFingerprint :: Bool -> Hash -> T.Text
keyFingerprint reusable key =
  fingerprintText ((if reusable then "key " else "uncached ") <> T.pack (show key))

-- | A file of bare @import@s has no definitions and no interface. Recording it
-- keeps the module in the index.
importOnlyFingerprint :: T.Text
importOnlyFingerprint = fingerprintText "import-only"

fingerprintText :: T.Text -> T.Text
fingerprintText what =
  T.intercalate
    ";"
    [ "format " <> T.pack (show indexFormatVersion),
      "agda " <> T.pack agdaVersion,
      what
    ]

-- | The declarations of a file, inside its own @module@ wrapper. OPTIONS
-- pragmas live in 'C.modPragmas' and are not included.
topDeclarations :: Source -> [C.Declaration]
topDeclarations src = case C.modDecls src.srcModule of
  [C.Module _ _ _ _ ds] -> ds
  ds -> ds

-- | True when every declaration is a bare @import@. @open import@ can
-- re-export, so it is typechecked.
isImportOnly :: Source -> Bool
isImportOnly src = case topDeclarations src of
  [] -> False
  ds -> all bareImport ds
  where
    bareImport (C.Import C.DontOpen _ _ _ _) = True
    bareImport _ = False

-- | Every module imported anywhere in a file.
importedModules :: Source -> [T.Text]
importedModules src = concatMap go (C.modDecls src.srcModule)
  where
    go = \case
      C.Import _ _ name _ _ -> [T.pack (prettyShow name)]
      C.Module _ _ _ _ ds -> concatMap go ds
      C.Private _ _ ds -> concatMap go ds
      C.Abstract _ ds -> concatMap go ds
      C.Mutual _ ds -> concatMap go ds
      C.InstanceB _ ds -> concatMap go ds
      C.Opaque _ ds -> concatMap go ds
      C.FunClause _ _ _ wh _ -> concatMap (concatMap go) (toList wh)
      _ -> []

--------------------------------------------------------------------------------
-- Agda sessions

-- | Every file is checked in a fresh type-checking state, so that one file's
-- imports do not accumulate into the next. The decoded interfaces are carried
-- over while the heap is small enough, so that they are not read again.
data AgdaSession = AgdaSession
  { persistent :: IORef (Maybe PersistentTCState),
    -- | The state after setting up the library that was used last.
    setup :: IORef (Maybe (LibName, TCState)),
    cacheLimit :: Word64
  }

newAgdaSession :: IO AgdaSession
newAgdaSession = do
  persistent <- newIORef Nothing
  setup <- newIORef Nothing
  -- in blocks of 4 KiB; 0 means no limit
  maxHeap <- (* 4096) . fromIntegral . maxHeapSize <$> getGCFlags
  let limit = 3 * 1024 * 1024 * 1024
      -- leave room for the module being checked and for copying collection
      cacheLimit = if maxHeap == 0 then limit else min limit (maxHeap `div` 4)
  pure AgdaSession {..}

inLibrary :: Run -> Library -> TCM a -> IO a
inLibrary run lib act = withCurrentDirectory lib.directory do
  let session = run.agda
      -- the builtins come first and ship without interfaces
      restricted =
        run.checked.interfaceOnly
          && Just lib.libName /= fmap (.libName) (listToMaybe run.checked.libraries)
  baseline <-
    readIORef session.setup >>= \case
      Just (name, baseline) | name == lib.libName -> pure baseline
      _ -> do
        state <-
          readIORef session.persistent
            >>= maybe initStateIO (pure . initStateFromPersistentState)
        (_, baseline) <- runTCM initEnv state (setUpLibrary lib)
        writeIORef session.setup (Just (lib.libName, baseline))
        writeIORef session.persistent (Just baseline.stPersistentState)
        pure baseline
  carried <- fromMaybe baseline.stPersistentState <$> readIORef session.persistent
  let start =
        baseline
          { stPersistentState =
              carried
                { stPersistentOptions = baseline.stPersistentState.stPersistentOptions,
                  stDecodedModules =
                    M.union carried.stDecodedModules baseline.stPersistentState.stDecodedModules
                }
          }
  (result, after) <- runTCM initEnv start do
    -- the callback belongs to the session, which all these states share
    setInteractionOutput $ if restricted then forbidChecking else id
    act
  writeIORef session.persistent . Just =<< trimCache session after.stPersistentState
  pure result

setUpLibrary :: Library -> TCM ()
setUpLibrary lib = do
  (Right (_, opts), _) <- pure $ runOptM $ parseBackendOptions [] [] defaultOptions
  setInteractionOutput id
  setCommandLineOptions =<< addTrustedExecutables opts {optTraceImports = 1}
  AgdaLibFile {_libPragmas = libOpts} <-
    libToTCM (getAgdaLibFile lib.directory) >>= \case
      [file] -> pure file
      [] -> aegleError $ pure "No libraries found to index"
      _ -> __IMPOSSIBLE__
  checkAndSetOptionsFromPragma libOpts
  importPrimitiveModules

-- | Handle Agda's messages as the terminal does, after the given filter.
setInteractionOutput :: (InteractionOutputCallback -> InteractionOutputCallback) -> TCM ()
setInteractionOutput wrap =
  modifySession lensInteractionOutputCallback $ const $ wrap defaultInteractionOutputCallback

-- | Abort when Agda announces that it is about to type-check a module. Its other
-- progress messages repeat the warnings stored in interfaces.
forbidChecking :: InteractionOutputCallback -> InteractionOutputCallback
forbidChecking next response = case response of
  Resp_RunningInfo _ message
    | Just rest <- T.stripPrefix "Checking " (T.stripStart (treeToTextNoAnn message)) ->
        liftIO $ throwIO $ NeedsTypeChecking $ T.takeWhile (/= ' ') rest
    | otherwise -> pure ()
  _ -> next response

resetAgdaSession :: AgdaSession -> IO ()
resetAgdaSession session = do
  writeIORef session.persistent Nothing
  writeIORef session.setup Nothing

-- | Drop the decoded interfaces if the live heap exceeds the limit. Without
-- RTS statistics the heap cannot be measured and nothing is kept.
trimCache :: AgdaSession -> PersistentTCState -> IO PersistentTCState
trimCache session state = do
  enabled <- getRTSStatsEnabled
  let large = (> session.cacheLimit) . gcdetails_live_bytes . gc <$> getRTSStats
  drop' <-
    if enabled
      then
        large >>= \case
          False -> pure False
          -- the figure may predate a collection of the old generation
          True -> performMajorGC *> large
      else pure True
  if drop'
    then do
      when enabled performMajorGC
      pure state {stDecodedModules = mempty}
    else pure state

--------------------------------------------------------------------------------
-- Utils

-- | Report the start and end of a phase of a library.
withLibraryEvents :: Run -> Library -> Phase -> Int -> ((Step -> IO ()) -> IO r) -> IO r
withLibraryEvents run lib phase total act = do
  let report = run.reporter . Event (libraryText lib) phase
  start <- getMonotonicTime
  report $ LibraryStarted total
  result <- act report
  end <- getMonotonicTime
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
