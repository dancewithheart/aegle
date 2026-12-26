-- | Tests of the comparison of modules, which needs no database.
module AnalogueTests (analogueTests) where

import Aegle.Cli.Analogues
import Aegle.Cli.Repeats (canonical, isTheorem)
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Prelude
import Data.Text qualified as T
import Test.Tasty
import Test.Tasty.HUnit

analogueTests :: [TestTree]
analogueTests =
  [ testCase "a renaming relates two theories and translates the missing lemma" $
      case compareModules (Just "Nat") (theory "Nat" "+" "ℕ" laws <> theory "Rat" "*" "ℚ" (take 3 laws) <> unrelated) of
        [a] -> do
          a.second @?= "Rat"
          map fst a.related @?= ["assoc", "comm", "swap"]
          map (bimap (.name) (.name)) a.renaming @?= [("+", "*"), ("ℕ", "ℚ")]
          a.onlyFirst @?= ["twice"]
          a.onlySecond @?= []
        as -> assertFailure (show (map (.second) as))
  , testCase "one renaming must fit all related statements" $
      -- in the second module, each law is about another operation
      map (.related) (compareModules (Just "Nat") (map unnamed (theory "Nat" "+" "ℕ" laws <> concat (zipWith (\op law -> theory "Mixed" op "ℚ" [law]) ["*", "-", "/"] laws))))
        @?= []
  , testCase "all pairs are listed once" $
      map (\a -> (a.first, a.second)) (compareModules Nothing (theory "Nat" "+" "ℕ" laws <> theory "Rat" "*" "ℚ" laws))
        @?= [("Nat", "Rat")]
  , testCase "the shape of a statement ignores names of variables and constants" $ do
      let a = statement "M" "x" (Pi "x" (constant "ℕ") (App (constant "P") (Var 0)))
          b = statement "M" "x" (Pi "y" (constant "ℚ") (App (constant "Q") (Var 0)))
          c = statement "M" "x" (Pi "x" (constant "ℕ") (App (constant "ℕ") (Var 0)))
      a.shape @?= b.shape
      assertBool "a repeated constant is part of the shape" (a.shape /= c.shape)
  , testCase "a statement does not depend on the direction of its equation or the names of variables" $ do
      let equal x t u = Pi x (constant "ℕ") (App (App (App (constant "_≡_") (constant "ℕ")) t) u)
          double = App (constant "double") (Var 0)
      canonical (equal "x" (Var 0) double) @?= canonical (equal "y" double (Var 0))
      assertBool "the sides are not forgotten" (canonical (equal "x" (Var 0) double) /= canonical (equal "x" double double))
  , testCase "functions are not theorems" $ do
      assertBool "x ≤ x" (isTheorem (Pi "x" (constant "ℕ") (App (App (constant "_≤_") (Var 0)) (Var 0))))
      assertBool "ℕ → ℕ" (not (isTheorem (Pi "x" (constant "ℕ") (constant "ℕ"))))
      assertBool "Fin n" (not (isTheorem (Pi "n" (constant "ℕ") (App (constant "Fin") (Var 0)))))
  ]
  where
    theory m op carrier = map \(x, law) -> statement m x (law (\s t -> App (App (constant op) s) t) (constant carrier))
    unrelated = [statement ("Other" <> T.pack (show i)) "other" U | i <- [1 .. 20 :: Int]]
    unnamed :: Statement QName -> Statement QName
    unnamed Statement {..} = Statement {name = source <> name, ..}

constant :: T.Text -> Term
constant = Opaque . QName "demo" "Demo" . Name

laws :: [(T.Text, (Term -> Term -> Term) -> Term -> Term)]
laws =
  [ ("assoc", \op a -> forall3 a (op (op x y) z === op x (op y z))),
    ("comm", \op a -> forall3 a (op x y === op y x)),
    ("swap", \op a -> forall3 a (op x (op y z) === op y (op x z))),
    ("twice", \op a -> forall3 a (op x x === op (op x x) x))
  ]
  where
    forall3 a = Pi "x" a . Pi "y" a . Pi "z" a
    (x, y, z) = (Var 2, Var 1, Var 0)
    s === t = App (App (constant "≡") s) t
