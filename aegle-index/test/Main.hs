module Main (main) where

import Aegle.Prelude
import Aegle.Core.Name qualified as TS
import Aegle.Database.Backend qualified as DB
import Aegle.Index qualified as Index
import Control.Foldl qualified as Foldl
import Data.Set qualified as S
import Paths_aegle_index (getDataFileName)
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = defaultMain tests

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
  , localOption (mkTimeout 60_000_000) $
      testCase "definitions with unconfirmed termination stay opaque" do
        fixture <- getDataFileName "test/fixtures/nonterminating"
        fragments <-
          Index.index (autoConfig fixture) silentLogger (Foldl.generalize Foldl.list)

        let definitions = allDefinitions fragments
            transparent name =
              [isJust d.body | d <- definitions, d.name.name == name]

        -- `iterate` is indexed, but its body is not unfolded
        transparent "iterate" @?= [False]
        -- terminating aliases remain transparent
        transparent "Pred" @?= [True]
  ]
  where
    config fixture = Index.Config [Index.LibraryConfig Index.None fixture]
    autoConfig fixture = Index.Config [Index.LibraryConfig (Index.AllExcept mempty) fixture]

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
