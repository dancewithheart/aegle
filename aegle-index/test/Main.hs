module Main (main) where

import Aegle.Prelude
import Aegle.Core.Name qualified as TS
import Aegle.Database.Backend qualified as DB
import Aegle.Index qualified as Index
import Aegle.Index.Dependencies
import Control.Foldl qualified as Foldl
import Data.Set qualified as S
import Agda.Interaction.Library (parseLibName)
import Control.Exception (try)
import Paths_aegle_index (getDataFileName)
import System.Directory
import System.Environment (setEnv)
import System.FilePath
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = do
  -- Isolate the tests from the user's Agda configuration. The libraries file
  -- lets Agda resolve `depend: dependency-base`.
  agdaDir <- (</> "aegle-index-test-agda") <$> getTemporaryDirectory
  createDirectoryIfMissing True agdaDir
  base <- getDataFileName "test/fixtures/dependency-base/dependency-base.agda-lib"
  writeFile (agdaDir </> "libraries") (base <> "\n")
  setEnv "AGDA_DIR" agdaDir
  defaultMain tests

tests :: TestTree
tests = testGroup "Aegle.Index"
  [ testCase "reexports refer to indexed definitions" do
      fixture <- getDataFileName "test/fixtures/reexports"
      fragments <-
        Index.index (config fixture) silentLogger (Foldl.generalize Foldl.list)

      let definitions = allDefinitions fragments
          exports = exportsFrom "Reexports" fragments
          indexedNames = S.fromList $ map (.name) definitions
          exportedNames = map (.exportAs.name) exports

      -- ordinary reexports survive
      assertBool "zero should be exported" $ "zero" `elem` exportedNames
      assertBool "suc should be exported" $ "suc" `elem` exportedNames
      -- erased reexports disappear
      assertBool "erased definitions should not be exported" $
        all (`notElem` exportedNames) ["lzero", "lsuc", "_⊔_", "Setω"]
      -- remaining reexports have an indexed target
      assertBool "reexports should reference indexed definitions" $
        all (\e -> e.canonicalName `S.member` indexedNames) exports
  , testCase "unconfigured dependencies are reported before indexing" do
      user <- getDataFileName "test/fixtures/dependency-user"
      result <-
        try @MissingDependencies $
          Index.index (config user) silentLogger (Foldl.generalize Foldl.length)
      case result of
        Left (MissingDependencies missing) ->
          missing
            @?= [MissingDependency (parseLibName "dependency-user") (parseLibName "dependency-base")]
        Right n -> assertFailure $ "indexing succeeded with " <> show n <> " fragments"
  , testCase "libraries that define the same module are rejected" do
      as <- getDataFileName "test/fixtures/duplicate-a"
      bs <- getDataFileName "test/fixtures/duplicate-b"
      result <-
        try @DuplicateModules $
          Index.index
            (Index.Config [Index.LibraryConfig Index.None p | p <- [as, bs]])
            silentLogger
            (Foldl.generalize Foldl.length)
      case result of
        Left (DuplicateModules dups) ->
          dups @?= [("Shared", [parseLibName "duplicate-a", parseLibName "duplicate-b"])]
        Right n -> assertFailure $ "indexing succeeded with " <> show n <> " fragments"
  , testCase "configured dependencies are indexed" do
      base <- getDataFileName "test/fixtures/dependency-base"
      user <- getDataFileName "test/fixtures/dependency-user"
      fragments <-
        Index.index
          (Index.Config [Index.LibraryConfig Index.None p | p <- [base, user]])
          silentLogger
          (Foldl.generalize Foldl.list)
      let names = map (.name.name) (allDefinitions fragments)
      assertBool "useUnit should be indexed" $ "useUnit" `elem` names
      assertBool "Unit should be indexed" $ "Unit" `elem` names
  ]
  where
    config fixture = Index.Config [Index.LibraryConfig Index.None fixture]

    silentLogger :: Index.Logger
    silentLogger _ _ = pure ()

    allDefinitions :: [DB.LibraryFragment] -> [DB.Definition]
    allDefinitions = concatMap (.definitions)

    exportsFrom :: TS.ModuleName -> [DB.LibraryFragment] -> [DB.Export]
    exportsFrom name fragments =
      [ e
      | f <- fragments
      , e <- f.exports
      , e.exportAs.moduleName == name
      ]
