-- | Tests of search by pattern that need no database.
module PatternTests (patternTests) where

import Aegle.Cli.Source
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Prelude
import Aegle.Search.Pattern
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Prettyprinter hiding (parens)
import Prettyprinter.Render.Text
import Test.Tasty
import Test.Tasty.HUnit

patternTests :: [TestTree]
patternTests =
  [ testCase "patterns are read with the usual precedence" $ do
      readAs "x + y * z ≡ y" @?= Right "(x + (y * z)) ≡ y"
      readAs "x + y + z ≡ y" @?= Right "((x + y) + z) ≡ y"
      readAs "∀ {x y} → x ≤ y → y ≤ x" @?= Right "(x : _) → (y : _) → x ≤ y → y ≤ x"
      readAs "⊢ ∣ x ∣ + ∣ y ∣ ≤ z" @?= Right "⊢ ((∣ x ∣) + (∣ y ∣)) ≤ z"
  , testCase "a bar is divisibility where that is possible" $ do
      readAs "x ∣ y * z → x ∣ y" @?= Right "x ∣ (y * z) → x ∣ y"
      readAs "x ∣ y ⊎ x ∣ z" @?= Right "(x ∣ y) ⊎ (x ∣ z)"
      readAs "x ∣ y → x ∣ z → x ∣ y + z" @?= Right "x ∣ y → x ∣ z → x ∣ (y + z)"
      readAs "suc ∣ x ∣ ≡ y" @?= Right "(suc (∣ x ∣)) ≡ y"
      readAs "x ∣ ∣ y ∣" @?= Right "x ∣ (∣ y ∣)"
      readAs "⊢ ∣ x * y ∣ ≡ ∣ x ∣ * ∣ y ∣" @?= Right "⊢ (∣ (x * y) ∣) ≡ ((∣ x ∣) * (∣ y ∣))"
  , testCase "a constructor called + does not hide addition" $
      readAs "suc x + y" @?= Right "(suc x) + y"
  , testCase "a letter is an operator only between arguments" $ do
      readAs "n C k ≡ y" @?= Right "(n C k) ≡ y"
      readAs "(suc n) C k ≡ y" @?= Right "((suc n) C k) ≡ y"
      readAs "suc C ≡ y" @?= Right "(suc C) ≡ y"
  , testCase "commas and names before a colon restrict the search" $
      readAs "comm : _+_, suc" @?= Right "comm : _+_, suc"
  , testCase "a comma after a variable bound by ∃ starts the body" $ do
      readAs "x ≤ y → ∃ z, x + z ≡ y" @?= readAs "x ≤ y → ∃ λ z → x + z ≡ y"
      readAs "∃ x y, x ≤ y" @?= readAs "∃ λ x → ∃ λ y → x ≤ y"
      readAs "∃ x, _+_, suc" @?= readAs "∃ λ x → _+_, suc"
  , testCase "errors name the unknown words" $ do
      readAs "frobnicate x ≡ y" @?= Left (UnknownNames ["frobnicate"])
      readAs "x ≡" @?= Left SyntaxError
      readAs "A → B → A" @?= Left NoConstant
  , testCase "implicit arguments are skipped and variables are consistent" $ do
      let comm = nat "x" (nat "y" (eq (plus (Var 1) (Var 0)) (plus (Var 0) (Var 1))))
      "x + y ≡ y + x" `matches` comm
      "x + y ≡ x + y" `misses` comm
      "(x y : ℕ) → x + y ≡ y + x" `matches` comm
  , testCase "hypotheses match in any order and may be omitted" $ do
      let antisym = nat "x" (nat "y" (le (Var 1) (Var 0) --> (le (Var 1) (Var 2) --> eq (Var 3) (Var 2))))
      "x ≤ y → y ≤ x → x ≡ y" `matches` antisym
      "y ≤ x → x ≤ y → x ≡ y" `matches` antisym
      "x ≤ y → x ≡ y" `matches` antisym
      "x ≤ y → x ≤ y → x ≡ y" `misses` antisym
      extra "x ≤ y → x ≡ y" antisym @?= Just 1
      extra "x ≤ y → y ≤ x → x ≡ y" antisym @?= Just 0
  , testCase "different variables for the same term are a worse match" $ do
      let same = nat "x" (eq (plus (Var 0) (Var 0)) (Var 0))
          distinct = nat "x" (nat "y" (eq (plus (Var 1) (Var 0)) (Var 1)))
      (.coincident) <$> rank "x + y ≡ x" same @?= Just 1
      (.coincident) <$> rank "x + y ≡ x" distinct @?= Just 0
      assertBool "the order of ranks" (rank "x + y ≡ x" distinct < rank "x + y ≡ x" same)
  , testCase "definitions in the statement are unfolded" $ do
      let statement = con "Commutative" `App` con "Nat" `App` con "_+_"
      "x + y ≡ y + x" `matches` statement
      "Commutative _+_" `matches` statement
  , testCase "an equation may have its sides exchanged" $ do
      let unit = nat "x" (eq (Var 0) (plus (con "zero") (Var 0)))
      (.reversed) <$> rank "0 + x ≡ x" unit @?= Just True
      (.reversed) <$> rank "x ≡ 0 + x" unit @?= Just False
  , testCase "the operands of sums and products may be exchanged" $ do
      let variants query = map (renderStrict . layoutPretty (LayoutOptions Unbounded) . pretty) . commutedQueries <$> parsePatterns definitions names query
      variants "x + y ≡ x" @?= Right ["(y + x) ≡ x"]
      variants "x + x ≡ x" @?= Right []
      variants "x ≤ y" @?= Right []
      variants "x * (y + 1) ≤ x" @?= Right ["(x * (1 + y)) ≤ x", "((y + 1) * x) ≤ x", "((1 + y) * x) ≤ x"]
  , testCase "a division may end with an instance argument" $ do
      let statement = nat "m" (nat "n" (Pi "_" (con "NonZero" `App` Var 0) (le (con "_/_" `App` Var 2 `App` Var 1 `App` Var 0) (Var 2))))
      "m / n ≤ m" `matches` statement
      "m / n ≤ n" `misses` statement
  , testCase "negated relations match their definitions" $ do
      let statement = nat "x" (nat "y" (con "_≱_" `App` Var 1 `App` Var 0))
      "¬ y ≤ x" `matches` statement
      "⊢ ¬ y ≤ y" `misses` statement
      "⊢ ¬ y ≤ x" `misses` nat "x" (nat "y" (le (Var 0) (Var 1)))
      "⊢ x ≱ y" `matches` (nat "x" (nat "y" (le (Var 0) (Var 1) --> con "⊥")))
  , testCase "a relation in the pattern is unfolded" $
      "⊢ x < y" `matches` nat "x" (nat "y" (le (con "suc" `App` Var 1) (Var 0)))
  , testCase "bound variables of λs do not capture" $ do
      let statement = nat "x" (con "map" `App` Lam "z" (plus (Var 0) (Var 1)))
      "map (λ a → a + x)" `matches` statement
      "map (λ a → x + a)" `matches` nat "x" (con "map" `App` Lam "z" (plus (Var 1) (Var 0)))
      "map (λ a → a + a)" `misses` statement
  , testCase "a declaration is shown with the modules around it" $ do
      let source =
            T.unlines
              [ "module M {a} (A : Set a) where",
                "module Inner (x : A)",
                "             (y : A) where",
                "  other : A",
                "  f : ∀ {z} →",
                "      A",
                "  f = x"
              ]
          position = T.length (fst (T.breakOn "f : ∀" source)) + 1
      declarationAt "M" "f" position source
        @?= Just
          Source
            { modules = ["module M {a} (A : Set a) where", "module Inner (x : A) (y : A) where"],
              declaration = "f : ∀ {z} →\n    A"
            }
      declarationAt "M" "g" position source @?= Nothing
  ]
  where
    readAs query = renderStrict . layoutPretty (LayoutOptions Unbounded) . pretty <$> parsePatterns definitions names query
    rank query statement = do
      q <- either (const Nothing) Just (parsePatterns definitions names query)
      matchQuery definitions q statement <|> matchQuery definitions (unfoldQuery q) statement
    extra query statement = (.extraHypotheses) <$> rank query statement
    matches query statement = assertBool (T.unpack query) (isJust (rank query statement))
    misses query statement = assertBool (T.unpack query) (isNothing (rank query statement))

    constants' = ["_≡_", "_≤_", "_<_", "_≱_", "_+_", "_*_", "_/_", "_∣_", "∣_∣", "_C_", "_⊎_", "¬_", "⊥", "+", "suc", "zero", "map", "Commutative", "∃"] :: [T.Text]
    names = KnownName "ℕ" "Demo" (q "Nat") : [KnownName x "Demo" (q x) | x <- constants']
    q x = QName "demo" "Demo" (Name x)
    con = Opaque . q
    a --> b = Pi "_" a b
    nat x = Pi x (con "Nat")
    eq a b = con "_≡_" `App` con "Nat" `App` a `App` b
    le a b = con "_≤_" `App` a `App` b
    plus a b = con "_+_" `App` a `App` b
    definitions =
      M.fromList
        [ (q "Commutative", Lam "A" (Lam "f" (Pi "x" (Var 1) (Pi "y" (Var 2) (con "_≡_" `App` Var 3 `App` (Var 2 `App` Var 1 `App` Var 0) `App` (Var 2 `App` Var 0 `App` Var 1)))))),
          (q "_<_", Lam "x" (Lam "y" (le (con "suc" `App` Var 1) (Var 0)))),
          (q "_≱_", Lam "x" (Lam "y" (le (Var 0) (Var 1) --> con "⊥")))
        ]
