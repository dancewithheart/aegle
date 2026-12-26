-- | Integration tests against PostgreSQL. They run only if
-- AEGLE_TEST_DATABASE_URL is set; the database is overwritten.
module Main (main) where

import Aegle.Cli.Add (LibraryFile (..), addInto, dependenciesOf)
import Aegle.Cli.Find (findItems)
import Aegle.Cli.Index (indexInto, indexSettings, legacySettings)
import Aegle.Cli.Search (compactResults)
import Aegle.Core.Name (QName (..))
import Aegle.Core.Term qualified as Core
import Data.Text.Lazy qualified as TL
import Data.Text.Lazy.Encoding qualified as TL
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Index qualified as Index
import AnalogueTests
import ApplyTests
import Aegle.Prelude
import Control.Exception (SomeException, bracket, try)
import Control.Foldl qualified as Foldl
import Data.IORef
import Data.List (isInfixOf)
import Data.Text qualified as T
import Hasql.Connection qualified as Connection
import Hasql.Connection.Setting qualified as Setting
import Hasql.Connection.Setting.Connection qualified as ConnSetting
import Hasql.Decoders qualified as Decoders
import Hasql.Encoders qualified as Encoders
import Hasql.Session qualified as Session
import Hasql.Statement (Statement (..))
import Paths_aegle_app (getDataFileName)
import ImportTests
import PatternTests
import ShapeTests
import LawTests
import System.Directory
import System.Environment
import System.FilePath
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = do
  agdaDir <- (</> "aegle-app-test-agda") <$> getTemporaryDirectory
  createDirectoryIfMissing True agdaDir
  writeFile (agdaDir </> "libraries") ""
  setEnv "AGDA_DIR" agdaDir
  url <- lookupEnv "AEGLE_TEST_DATABASE_URL"
  defaultMain $ testGroup "Aegle index" $
    outputTests <> analogueTests <> shapeTests <> lawTests <> applyTests <> patternTests <> importTests <> settingsTests <> maybe [] (resumeTests . T.pack) url

outputTests :: [TestTree]
outputTests =
  [ testCase "compact results retain Unicode, origin and position" $ do
      let text = render [item]
      for_ ["\"name\":\"Demo.≤-refl\"", "\"sourceModule\":\"Demo\"", "\"position\":17", "\"truncated\":false"] $ \field ->
        assertBool (TL.unpack text) (field `TL.isInfixOf` text)
  , testCase "one extra match sets truncated and stays out of the results" $ do
      let text = render [item, item]
      TL.count "≤-refl" text @?= 1
      assertBool "truncated flag" ("\"truncated\":true" `TL.isInfixOf` text)
  , testCase "copies at one type are grouped, specialisations are not" $ do
      let named x origin t =
            LibraryItem (QName "demo" "Demo" x) DKFunction [] t t "Demo" 1 (QName "demo" "Demo" <$> origin)
          results =
            [ named "N.f" (Just "M.f") Core.U,
              named "other" Nothing Core.U,
              named "M.f" Nothing Core.U,
              named "O.f" (Just "M.f") (Core.Pi "_" Core.U Core.U),
              named "P.f" (Just "M.f") Core.U
            ]
          names (x, others) = (x.canonicalName.name, map (.name) others)
      map names (groupCopies id results)
        @?= [("M.f", ["N.f", "P.f"]), ("other", []), ("O.f", [])]
  ]
  where
    item = LibraryItem (QName "demo" "Demo" "≤-refl") DKFunction [] Core.U Core.U "Demo" 17 Nothing
    render = TL.decodeUtf8 . compactResults 1

settingsTests :: [TestTree]
settingsTests =
  [ testCase "a checkout replaces the registered copy of its library" $ do
      let library path name depends = LibraryFile {..}
          own = library "checkout" "a" ["b"]
          registered = [library "old" "a" ["b"], library "b" "b" ["c"], library "c" "c" [], library "d" "d" ["a"]]
      map (.path) (dependenciesOf own registered) @?= ["checkout", "b", "c"]
  , testCase "settings of earlier versions are recognised" $
      for_ [legacy (config [std]), legacy timed, "(1,\"2.9.0\",Just 10.0)"] $ \old ->
        assertBool (T.unpack old) (legacySettings `T.isPrefixOf` old)
  ]
  where
    std = Index.LibraryConfig (Index.AllExcept mempty) "stdlib"
    config libs = Index.Config libs Nothing Nothing False mempty
    timed = (config [std]) {Index.definitionTimeout = Just 1}

-- | A settings string of an earlier version.
legacy :: Index.Config -> T.Text
legacy config = T.pack $ show (Index.indexFormatVersion, Index.agdaVersion, config)

resumeTests :: T.Text -> [TestTree]
resumeTests url =
  [ testCase "an interrupted translation resumes to the result of a clean run" $ withFixtures \dir -> do
      let libs = [resume dir]
      _ <- runIndex url Fresh libs
      clean <- snapshot url

      -- 41 primitive modules and one module of the fixture are stored
      interrupted <- try @SomeException $ runIndexWith url Fresh libs Index.silentReporter (interruptAfter 42)
      assertInterrupted interrupted
      partial <- snapshot url
      assertBool "the interrupted run stored a part" $ partial /= clean

      (skipped, _) <- runIndex url Resume libs
      length skipped @?= 42
      resumed <- snapshot url
      resumed @?= clean
  , testCase "an interrupted collection resumes to the result of a clean run" $ withFixtures \dir -> do
      let libs = [resume dir]
      _ <- runIndex url Fresh libs
      clean <- snapshot url

      -- Fail after the second module of the fixture has been collected
      collected <- newIORef []
      let reporter event = case event.step of
            Index.ModuleFinished _ _ file _
              | event.library == "resume", event.phase == Index.Collect -> do
                  modifyIORef' collected (file :)
                  n <- length <$> readIORef collected
                  when (n == 2) $ throwIO Interrupted
            _ -> pure ()
      interrupted <- try @SomeException $ runIndexWith url Fresh libs reporter id
      assertInterrupted interrupted
      first : _ <- reverse <$> readIORef collected

      (_, events) <- runIndex url Resume libs
      assertBool "the collected module was loaded again" $ takeFileName first `elem` cached events
      resumed <- snapshot url
      resumed @?= clean
  , testCase "uses follows statements, including a named definition" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [resume dir, alias dir]
      let users name limit = withConnection url \conn ->
            map (\q -> T.replace "\"" "" (T.pack (show q.moduleName <> "." <> show q.name))) <$> statementUsers conn [name] Nothing limit
      found <- users "Base.Unit" 10
      sort found @?= (["Base.Unit.unit", "Dependent.const"] :: [T.Text])
      first <- users "Base.Unit" 1
      length first @?= 1
      named <- users "Alias.Types.Endo" 10
      named @?= ["Alias.idEndo"]
  , testCase "a run without changes loads no module" $ withFixtures \dir -> do
      let libs = [resume dir]
      _ <- runIndex url Fresh libs
      clean <- snapshot url
      (_, events) <- runIndex url Resume libs
      finished events @?= []
      assertBool "expected cached modules" $ "Independent.agda" `elem` cached events
      again <- snapshot url
      again @?= clean
      report <- withConnection url indexStatus
      assertBool (show report) $ any ("resume: complete, 3 fingerprinted modules" `T.isPrefixOf`) report
      assertBool (show report) $ "Final cleanup of the last run: confirmed." `elem` report
  , testCase "a changed module and its dependents are reindexed" $ withFixtures \dir -> do
      let libs = [resume dir]
      _ <- runIndex url Fresh libs
      appendFile (dir </> "resume" </> "src" </> "Base.agda") "\nanother : Unit\nanother = unit\n"

      (skipped, events) <- runIndex url Resume libs
      let fixtureSkipped = [m | SourceModule "resume" m <- skipped]
      fixtureSkipped @?= ["Independent"]
      assertBool "stale metadata was reused" $
        all (`elem` finished events) ["Base.agda", "Dependent.agda"]
      assertBool "unchanged module was loaded" $ "Independent.agda" `elem` cached events
      resumed <- snapshot url

      _ <- runIndex url Fresh libs
      clean <- snapshot url
      resumed @?= clean
  , testCase "a removed source file loses its rows" $ withFixtures \dir -> do
      let libs = [resume dir]
      _ <- runIndex url Fresh libs
      removeFile (dir </> "resume" </> "src" </> "Independent.agda")
      _ <- runIndex url Resume libs
      resumed <- snapshot url
      assertBool "rows remain" $ not (any (T.isInfixOf "Independent") (concat resumed))
      _ <- runIndex url Fresh libs
      clean <- snapshot url
      resumed @?= clean
  , testCase "removing a completed library is refused" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [resume dir, alias dir]
      before <- snapshot url
      result <- try @LibrariesRemoved $ runIndex url Resume [resume dir]
      assertBool "LibrariesRemoved expected" $ isLeft result
      after <- snapshot url
      after @?= before
  , testCase "a library that never completed can be removed" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [resume dir]
      clean <- snapshot url
      let reporter event = when (event.library == "alias") $ throwIO Interrupted
      interrupted <- try @SomeException $
        runIndexWith url Fresh [resume dir, alias dir] reporter id
      assertInterrupted interrupted
      _ <- runIndex url Resume [resume dir]
      resumed <- snapshot url
      resumed @?= clean
  , testCase "a later re-export updates the earlier library" $ withFixtures \dir -> do
      let both = [alias dir, reexport dir]
          idEndo = filter (T.isInfixOf "Alias.idEndo") . concat . take 1
      _ <- runIndex url Fresh [alias dir]
      opaque <- snapshot url
      _ <- runIndex url Resume both
      incremental <- snapshot url
      assertBool "the re-export did not change the signature" $ idEndo opaque /= idEndo incremental
      _ <- runIndex url Fresh both
      full <- snapshot url
      incremental @?= full
  , testCase "adding files gives the rows of a complete run, which then has nothing to do" $ withFixtures \dir -> do
      let libs = [resume dir]
          source m = dir </> "resume" </> "src" </> m <.> "agda"
          addModules ms = withConnection url \conn -> addInto conn [dir </> "resume"] ms
      _ <- runIndex url Fresh libs
      full <- snapshot url
      -- Base is a new import of the added module
      for_ ["Base", "Dependent"] \m -> renameFile (source m) (dir </> m)
      _ <- runIndex url Fresh libs
      partial <- snapshot url
      assertBool "modules are missing" $ partial /= full
      for_ ["Base", "Dependent"] \m -> renameFile (dir </> m) (source m)
      failed <- addModules ["Dependent"]
      failed @?= False
      added <- snapshot url
      added @?= full
      (_, events) <- runIndex url Resume libs
      finished events @?= []
  , testCase "a file without a current interface is refused and changes nothing" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [resume dir]
      before <- snapshot url
      appendFile (dir </> "resume" </> "src" </> "Dependent.agda") "\nnew : Unit\nnew = unit\n"
      failed <- withConnection url \conn -> addInto conn [dir </> "resume"] ["Dependent"]
      failed @?= True
      after <- snapshot url
      after @?= before
  , testCase "legacy settings are replaced and fingerprints kept" $ withFixtures \dir -> do
      let libs = [resume dir]
          config = Index.Config libs Nothing Nothing False mempty
      _ <- runIndex url Fresh libs
      before <- snapshot url
      withConnection url \conn -> do
        setSettings conn (legacy config)
        refused <- try @SettingsChanged $
          prepareBuild conn (ResumeAccepting "(2,") indexSettings
        assertBool "unknown settings must be refused" (isLeft refused)
      (_, events) <- runIndex url Resume libs
      finished events @?= []
      after <- snapshot url
      after @?= before
      withConnection url \conn -> void $ prepareBuild conn Resume indexSettings
  , testCase "resuming with other settings is refused" $ withConnection url \conn -> do
      migrate conn
      _ <- prepareBuild conn Fresh "settings 1"
      result <- try @SettingsChanged $ prepareBuild conn Resume "settings 2"
      assertBool "SettingsChanged expected" $ isLeft result
  , testCase "exact lookup respects the defining library and qualified re-exports" $ withFixtures \dir -> do
      appendFile (dir </> "resume" </> "src" </> "Independent.agda") "\nopen import Dependent public using (const)\n"
      _ <- runIndex url Fresh [resume dir]
      withConnection url \conn -> do
        let names q l = map (.canonicalName) <$> lookupItems conn q l 5
        direct <- names "Dependent.const" (Just "resume")
        direct @?= [QName "resume" "Dependent" "const"]
        alias <- names "Independent.const" Nothing
        alias @?= direct
        other <- names "Dependent.const" (Just "other")
        other @?= []
        unqualified <- names "const" Nothing
        unqualified @?= direct
  , testCase "copies exposed under new names are found by these names" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [renaming dir]
      withConnection url \conn -> do
        let names q = map (.canonicalName) <$> lookupItems conn q Nothing 5
            own m x = [QName "renaming" m x]
        left <- names "left"
        left @?= own "Renaming" "left"
        right <- names "right"
        right @?= own "Renaming" "right"
        dual <- names "dual"
        dual @?= own "Renaming.Dual" "dual"
        original <- names "same"
        original @?= own "Renaming.Law" "same"
        exported <- moduleExports conn "Renaming"
        sort exported @?= ["One", "left", "one", "right"]
        constructors <- namesWithParts conn ["one"]
        sort (nubOrd [path | (_, path, _) <- constructors]) @?= ["Renaming", "Renaming.One"]
  , testCase "fields of known records are replaced by the definitions they hold" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [renaming dir]
      withConnection url \conn -> do
        let mentions x name = map (\i -> T.count x (T.pack (show i.signature))) <$> lookupItems conn name Nothing 5
        mentions "first" "same-first" >>= (@?= [2])
        mentions "mul" "same-first" >>= (@?= [0])
        -- here mul x y is y
        mentions "mul" "same-second" >>= (@?= [0])
  , testCase "functions whose parameters Agda drops keep their names" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [renaming dir]
      withConnection url \conn -> do
        items <- lookupItems conn "unfolded" Nothing 5
        let signatures = map (.signature) items
            count x = map (T.count x . T.pack . show) signatures
        -- three products and one square; before, only `mul` was left
        count "prod" @?= [3]
        count "square" @?= [1]
        count "mul" @?= [0]
  , testCase "find filters by names in the database and matches the statements" $ withFixtures \dir -> do
      _ <- runIndex url Fresh [resume dir, alias dir]
      withConnection url \conn -> do
        let found query library =
              either (fail . displayException) (pure . map (\(_, item) -> item.canonicalName.name) . snd)
                =<< findItems conn library query
        inConclusion <- found "Unit → Unit" Nothing
        inConclusion @?= ["const"]
        anywhere <- found "Unit" Nothing
        sort anywhere @?= ["const", "unit"]
        restricted <- found "uni : Unit" (Just "resume")
        restricted @?= ["unit"]
        other <- found "Unit" (Just "alias")
        other @?= []
        unfolded <- found "(A : Set) → Endo A" Nothing
        unfolded @?= ["idEndo"]
        unknown <- findItems conn Nothing "Unitt"
        assertBool "unknown name" (isLeft unknown)
        (modules, names) <- namesContaining conn 5 ["UNI"]
        (modules, "unit" `elem` names) @?= (["Agda.Builtin.Unit"], True)
  ]

data Interrupted = Interrupted
  deriving stock (Eq, Show)
  deriving anyclass (Exception)

assertInterrupted :: Either SomeException a -> Assertion
assertInterrupted = \case
  Left e -> assertBool (displayException e) ("Interrupted" `isInfixOf` displayException e)
  Right _ -> assertFailure "the run was not interrupted"

-- | Fail before the builder receives fragment @n + 1@.
interruptAfter :: Int -> DbBuilder IO a -> DbBuilder IO a
interruptAfter n (Foldl.FoldM step begin done) =
  Foldl.FoldM
    (\(i, x) a -> if i >= n then throwIO Interrupted else (i + 1,) <$> step x a)
    ((0 :: Int,) <$> begin)
    (done . snd)

-- | Index the libraries and return the modules whose translation was skipped
-- and the progress events.
runIndex :: T.Text -> BuildMode -> [Index.LibraryConfig] -> IO ([SourceModule], [Index.Event])
runIndex url mode libs = do
  events <- newIORef []
  skipped <- runIndexWith url mode libs (\event -> modifyIORef' events (event :)) id
  (skipped,) . reverse <$> readIORef events

runIndexWith ::
  T.Text ->
  BuildMode ->
  [Index.LibraryConfig] ->
  Index.Reporter ->
  (DbBuilder IO HealthCheck -> DbBuilder IO HealthCheck) ->
  IO [SourceModule]
runIndexWith url mode libs reporter wrap = withConnection url \conn -> do
  let config = Index.Config libs Nothing Nothing False mempty
      skipped = Foldl.generalize $ Foldl.prefilter (isNothing . (.content)) $ Foldl.premap (.source) Foldl.list
  (_, s) <- indexInto conn (mode == Fresh) config (\_ _ -> pure ()) reporter do
    (,) <$> wrap (newDbBuilder conn) <*> skipped
  pure s

-- | Source files reported as unchanged.
cached :: [Index.Event] -> [FilePath]
cached events = [takeFileName file | Index.Event _ _ (Index.ModuleCached _ _ file) <- events]

-- | Source files that were loaded.
finished :: [Index.Event] -> [FilePath]
finished events = [takeFileName file | Index.Event _ _ (Index.ModuleFinished _ _ file _) <- events]

setSettings :: Connection.Connection -> T.Text -> IO ()
setSettings conn settings =
  orThrow $ Session.run (Session.statement settings statement) conn
  where
    statement =
      Statement
        "UPDATE index_settings SET settings = $1"
        (Encoders.param (Encoders.nonNullable Encoders.text))
        Decoders.noResult
        True

-- | All rows that indexing produces, except identity columns (which depend
-- on insertion order), as sorted text.
snapshot :: T.Text -> IO [[T.Text]]
snapshot url = withConnection url \conn ->
  for tables \(table, columns) -> do
    let query =
          "SELECT COALESCE(array_agg(x ORDER BY x), '{}') FROM (SELECT ("
            <> columns
            <> ") :: text AS x FROM "
            <> table
            <> ") s"
        decoder =
          Decoders.singleRow $ Decoders.column $ Decoders.nonNullable $
            Decoders.listArray (Decoders.nonNullable Decoders.text)
    orThrow $ Session.run (Session.statement () (Statement (fromString query) Encoders.noParams decoder True)) conn
  where
    tables :: [(String, String)]
    tables =
      [ ( "library_items",
          "canonical_name, kind, signature, original_signature, body, arity, arity_has_var, polymorphic, result_head, result_head_top, module_name, position, source_module"
        ),
        ("exports", "canonical_name, export_as_qual, export_as_qual_, export_as_unqual, source_module"),
        ("indexed_modules", "source_module, fingerprint"),
        ("module_metadata", "source_module"),
        ("indexed_libraries", "library, complete")
      ]

withConnection :: T.Text -> (Connection.Connection -> IO r) -> IO r
withConnection url =
  bracket
    (Connection.acquire [Setting.connection (ConnSetting.string url)] >>= either (fail . show) pure)
    Connection.release

resume, alias, reexport, renaming :: FilePath -> Index.LibraryConfig
resume dir = Index.LibraryConfig (Index.AllExcept mempty) (dir </> "resume")
alias dir = Index.LibraryConfig Index.None (dir </> "alias")
reexport dir = Index.LibraryConfig (Index.AllExcept mempty) (dir </> "reexport")
renaming dir = Index.LibraryConfig (Index.AllExcept mempty) (dir </> "renaming")

-- | Copy the fixtures to a fresh directory, so that tests can modify them, and
-- register them so that one can depend on another.
withFixtures :: (FilePath -> IO r) -> IO r
withFixtures act = do
  tmp <- (</> "aegle-app-test-fixtures") <$> getTemporaryDirectory
  removePathForcibly tmp
  for_ fixtures \(lib, modules) -> do
    fixture <- getDataFileName ("test/fixtures" </> lib)
    createDirectoryIfMissing True (tmp </> lib </> "src")
    copyFile (fixture </> lib <.> "agda-lib") (tmp </> lib </> lib <.> "agda-lib")
    for_ modules \m ->
      copyFile (fixture </> "src" </> m <.> "agda") (tmp </> lib </> "src" </> m <.> "agda")
  agdaDir <- getEnv "AGDA_DIR"
  writeFile (agdaDir </> "libraries") $
    unlines [tmp </> lib </> lib <.> "agda-lib" | (lib, _) <- fixtures]
  act tmp
  where
    fixtures =
      [ ("resume", ["Base", "Dependent", "Independent"]),
        ("alias", ["Alias"]),
        ("renaming", ["Parameters", "Renaming"]),
        ("reexport", ["Reexport"])
      ]
