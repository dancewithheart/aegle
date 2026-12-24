-- | Tests of the application of lemmas, which need no database.
module ApplyTests (applyTests) where

import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Prelude
import Aegle.Search.Apply
import Aegle.Search.Pattern
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Test.Tasty
import Test.Tasty.HUnit

applyTests :: [TestTree]
applyTests =
  [ testCase "variables of the lemma stand for terms of the goal" $
      fmap (.missing) (applications M.empty (Just ((x * x) ≤ z)) [] transitive) @?= Just [(x * x) ≤ PVar "?b", PVar "?b" ≤ z]
  , testCase "an assumption proves a premise and determines the others" $ do
      let a = applications M.empty (Just ((x * x) ≤ z)) [(x * x) ≤ y] transitive
      fmap (.missing) a @?= Just [y ≤ z]
      fmap (.used) a @?= Just (S.singleton 0)
  , testCase "variables of the goal are fixed" $
      applications M.empty (Just (x ≤ y)) [] squares @?= Nothing
  , testCase "without a goal, all premises must be proved" $ do
      fmap (.conclusion) (applications M.empty Nothing [x ≤ y, y ≤ z] transitive) @?= Just (x ≤ z)
      applications M.empty Nothing [x ≤ y] transitive @?= Nothing
  ]
  where
    (x, y, z) = (PVar "x", PVar "y", PVar "z")
    (≤) = operator "_≤_"
    (*) = operator "_*_"
    operator op a b = PApp (PConst (Constant op (S.singleton (QName "demo" "Demo" (Name op))) M.empty)) [a, b]
    -- ∀ a b c → a ≤ b → b ≤ c → a ≤ c
    transitive = Pi "a" n . Pi "b" n . Pi "c" n $ Pi "_" (le (Var 2) (Var 1)) (Pi "_" (le (Var 2) (Var 1)) (le (Var 4) (Var 2)))
    -- ∀ a → a * a ≤ a
    squares = Pi "a" n (le (binary "_*_" (Var 0) (Var 0)) (Var 0))
    n = Opaque (QName "demo" "Demo" "ℕ")
    le = binary "_≤_"
    binary :: T.Text -> Term -> Term -> Term
    binary op a = App (App (Opaque (QName "demo" "Demo" (Name op))) a)
