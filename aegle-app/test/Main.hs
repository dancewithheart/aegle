-- | Integration tests against PostgreSQL. They run only if
-- AEGLE_TEST_DATABASE_URL is set; the database is overwritten.
module Main (main) where

import Aegle.Cli.Index (compatibleSettings)
import Aegle.Cli.Search (compactResults)
import Aegle.Core.Name (QName (..))
import Aegle.Core.Term qualified as Core
import Data.Text.Lazy qualified as TL
import Data.Text.Lazy.Encoding qualified as TL
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Index qualified as Index
import Aegle.Prelude
import Control.Exception (bracket, try)
import Control.Foldl qualified as Foldl
import Data.Text qualified as T
import Hasql.Connection qualified as Connection
import Hasql.Connection.Setting qualified as Setting
import Hasql.Connection.Setting.Connection qualified as ConnSetting
import Hasql.Decoders qualified as Decoders
import Hasql.Encoders qualified as Encoders
import Hasql.Session qualified as Session
import Hasql.Statement (Statement (..))
import Paths_aegle_app (getDataFileName)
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
    outputTests <> settingsTests <> maybe [] (resumeTests . T.pack) url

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
  ]
  where
    item = LibraryItem (QName "demo" "Demo" "≤-refl") DKFunction [] Core.U Core.U "Demo" 17
    render = TL.decodeUtf8 . compactResults 1

settingsTests :: [TestTree]
settingsTests =
  [ testCase "appending a library preserves the original settings" $
      assertBool "prefix missing" (old `elem` compatibleSettings extended)
  , testCase "changing timeout, transparency, path or order requires a new index" $
      for_ [extended {Index.definitionTimeout = Just 1},
            config [Index.LibraryConfig Index.None "stdlib", local],
            config [local, std], config [local], config []] $ \new ->
        assertBool (show new) (old `notElem` compatibleSettings new)
  ]
  where
    std = Index.LibraryConfig (Index.AllExcept mempty) "stdlib"
    local = Index.LibraryConfig Index.None "local"
    config libs = Index.Config libs Nothing mempty
    extended = config [std, local]
    old = T.pack $ show (Index.indexFormatVersion, Index.agdaVersion, config [std])

resumeTests :: T.Text -> [TestTree]
resumeTests url =
  [ testCase "an interrupted run resumes to the result of a clean run" $ withFixture \lib -> do
      _ <- runIndex url Fresh lib id
      clean <- snapshot url

      -- 41 primitive modules and one module of the fixture are stored
      interrupted <- try @Index.IndexFailure $ runIndex url Fresh lib (interruptAfter 42)
      either (Just . (.cause)) (const Nothing) interrupted @?= Just "Interrupted"
      partial <- snapshot url
      assertBool "the interrupted run stored a part" $ partial /= clean

      skipped <- runIndex url Resume lib id
      length skipped @?= 42
      resumed <- snapshot url
      resumed @?= clean
  , testCase "a changed module and its dependents are reindexed" $ withFixture \lib -> do
      _ <- runIndex url Fresh lib id
      appendFile (lib </> "src" </> "Base.agda") "\nanother : Unit\nanother = unit\n"

      skipped <- runIndex url Resume lib id
      let fixtureSkipped = [m | SourceModule "resume" m <- skipped]
      fixtureSkipped @?= ["Independent"]
      resumed <- snapshot url

      _ <- runIndex url Fresh lib id
      clean <- snapshot url
      resumed @?= clean
  , testCase "resuming with other settings is refused" $ withConnection url \conn -> do
      migrate conn
      _ <- prepareBuild conn Fresh "settings 1"
      result <- try @SettingsChanged $ prepareBuild conn Resume "settings 2"
      assertBool "SettingsChanged expected" $ isLeft result
  , testCase "exact lookup respects the defining library and qualified re-exports" $ withFixture \lib -> do
      appendFile (lib </> "src" </> "Independent.agda") "\nopen import Dependent public using (const)\n"
      _ <- runIndex url Fresh lib id
      withConnection url \conn -> do
        let names q l = map (.canonicalName) <$> lookupItems conn q l 5
        direct <- names "Dependent.const" (Just "resume")
        direct @?= [QName "resume" "Dependent" "const"]
        alias <- names "Independent.const" Nothing
        alias @?= direct
        other <- names "Dependent.const" (Just "other")
        other @?= []
  , testCase "appending libraries preserves fingerprints and refuses rollback" $
      withFixture \lib -> do
        _ <- runIndex url Fresh lib id
        before <- snapshot url
        withConnection url \conn -> do
          old <- prepareBuild conn Resume "test"
          assertBool "expected completed modules" (not (null old))
          kept <- prepareBuild conn (AppendLibraries ["test"]) "extended"
          kept @?= old
          again <- prepareBuild conn Resume "extended"
          again @?= old
          rollback <- try @SettingsChanged $ prepareBuild conn Resume "test"
          assertBool "removing a library must fail" (isLeft rollback)
        after <- snapshot url
        after @?= before
  ]

data Interrupted = Interrupted
  deriving stock (Eq, Show)
  deriving anyclass (Exception)

-- | Fail before the builder receives fragment @n + 1@.
interruptAfter :: Int -> DbBuilder IO a -> DbBuilder IO a
interruptAfter n (Foldl.FoldM step begin done) =
  Foldl.FoldM
    (\(i, x) a -> if i >= n then throwIO Interrupted else (i + 1,) <$> step x a)
    ((0 :: Int,) <$> begin)
    (done . snd)

-- | Index the library and return the modules that were skipped.
runIndex :: T.Text -> BuildMode -> FilePath -> (DbBuilder IO HealthCheck -> DbBuilder IO HealthCheck) -> IO [SourceModule]
runIndex url mode lib wrap = withConnection url \conn -> do
  migrate conn
  indexedModules <- prepareBuild conn mode "test"
  let config = Index.Config [Index.LibraryConfig (Index.AllExcept mempty) lib] Nothing indexedModules
      skipped = Foldl.generalize $ Foldl.prefilter (isNothing . (.content)) $ Foldl.premap (.source) Foldl.list
  (_, s) <- Index.index config (\_ _ -> pure ()) Index.silentReporter do
    (,) <$> wrap (newDbBuilder conn) <*> skipped
  pure s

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
        ("indexed_modules", "source_module, fingerprint")
      ]

withConnection :: T.Text -> (Connection.Connection -> IO r) -> IO r
withConnection url =
  bracket
    (Connection.acquire [Setting.connection (ConnSetting.string url)] >>= either (fail . show) pure)
    Connection.release

-- | Copy the fixture to a fresh directory, so that tests can modify it.
withFixture :: (FilePath -> IO r) -> IO r
withFixture act = do
  fixture <- getDataFileName "test/fixtures/resume"
  tmp <- (</> "aegle-app-test-resume") <$> getTemporaryDirectory
  removePathForcibly tmp
  createDirectoryIfMissing True (tmp </> "src")
  copyFile (fixture </> "resume.agda-lib") (tmp </> "resume.agda-lib")
  for_ ["Base", "Dependent", "Independent"] \m ->
    copyFile (fixture </> "src" </> m <.> "agda") (tmp </> "src" </> m <.> "agda")
  act tmp
