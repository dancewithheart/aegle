-- | Tests of import suggestions and outlines that need no database.
module ImportTests (importTests) where

import Aegle.Cli.Import
import Aegle.Cli.Names
import Aegle.Cli.Outline.Parser
import Aegle.Cli.Scan
import Aegle.Cli.Source (Source (..))
import Aegle.Core.Name
import Aegle.Prelude
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Test.Tasty
import Test.Tasty.HUnit

importTests :: [TestTree]
importTests =
  [ testCase "declarations of nested modules are found in the source" $ do
      let source = "module Demo (A : Set) where\nmodule Limit (n : ℕ) where\n  w-unique : A\n  private\n    hidden : A\nother : A\n"
          find q = [(qualifiedName h, h.line) | h <- hitsIn "Demo.agda" "Demo" q source]
      find "w-unique" @?= [("Demo.Limit.w-unique", 3)]
      find "Limit.w-unique" @?= [("Demo.Limit.w-unique", 3)]
      find "Demo.w-unique" @?= []
      find "hidden" @?= []
      map (.source.modules) (hitsIn "Demo.agda" "Demo" "w-unique" source) @?= [["module Demo (A : Set) where", "module Limit (n : ℕ) where"]]
  , testCase "import statements are read with their directives" $ do
      let source =
            T.unlines
              [ "module Demo where",
                "open import Data.Nat.Base using (ℕ; _+_; module ℕ) renaming (_*_ to _×_)  -- using (no)",
                "import Data.Rational.Properties as Q",
                "open import Data.List.Base",
                "  hiding (map)",
                "  using ([])",
                "f = open-import"
              ]
      importsOf source
        @?= [ Import 2 True "Data.Nat.Base" Nothing (Just ["ℕ", "_+_", "ℕ"]) ["_*_"],
              Import 3 False "Data.Rational.Properties" (Just "Q") Nothing [],
              Import 4 True "Data.List.Base" Nothing (Just ["[]"]) []
            ]
  , testCase "missing names are read from Agda's messages" $ do
      let missing x n = Missing x (Just ("/src/A.agda", n))
      missingNames
        ( T.unlines
            [ "/src/A.agda:7.20-24: error: [NotInScope]",
              "Not in scope:",
              "  Q.nonNegative",
              "  at /src/A.agda:7.20-24",
              "    (did you mean 'Q.nonNegative⁻¹'?)",
              "when scope checking Q.nonNegative",
              "Not in scope:",
              "  ∷ at",
              "  nothing"
            ]
        )
        @?= [missing "Q.nonNegative" 7]
  , testCase "the usual module comes first and local names are not suggested" $ do
      let files = S.fromList ["Data.Nat.Base", "Data.Nat", "Data.List.Base", "Data.Vec", "Data.Sum", "Data.Product", "Tensor"]
          exported = [Exported n m (QName "l" "D" (coerce d)) | (n, m, d) <- table]
          table =
            [ ("suc", "Data.Nat", "suc"),
              ("suc", "Data.Nat.Base", "suc"),
              ("suc", "Data.Nat.Base.ℕ", "suc"),
              ("_∷_", "Data.Vec", "v"),
              ("_∷_", "Data.List.Base", "l"),
              ("[_,_]", "Data.Sum", "either"),
              ("_,_", "Data.Product", "pair"),
              ("kron", "Tensor.Ops", "kron"),
              ("w", "Tensor", "w")
            ]
          counts = M.fromList [(("suc", "Data.Nat.Base"), 5), (("_∷_", "Data.List.Base"), 3), (("w", "Tensor"), 2), (("[_,_]", "Data.Sum"), 9)]
          from imports x = [(s.name, s.file, s.inner, s.count) | s <- suggest files counts imports exported x]
      from [] "suc" @?= [("suc", "Data.Nat.Base", "", 5), ("suc", "Data.Nat", "", 0)]
      from [] "∷" @?= [("_∷_", "Data.List.Base", "", 3), ("_∷_", "Data.Vec", "", 0)]
      from [] "," @?= [("_,_", "Data.Product", "", 0)]
      from [] "[" @?= [("[_,_]", "Data.Sum", "", 9)]
      from [] "kron" @?= [("kron", "Tensor", "Ops", 0)]
      from [] "w" @?= []
  , testCase "similar names ignore the choice of variables" $ do
      let names = ["p≤p⊔q", "p≤q⊔p", "neg-injective", "*-comm"]
      take 1 (similarNames 0.6 "n≤m⊔n" names) @?= ["p≤q⊔p"]
      similarNames 0.6 "neg-injectve" names @?= ["neg-injective"]
      similarNames 0.6 "frobnicate" names @?= []
  , testCase "names that contain the word come before similar names" $ do
      let names = ["delta-right", "Delta-R", "sum-split", "sum-splits", "split"]
      namesLike "delta-r" names @?= ["Delta-R", "delta-right"]
      namesLike "split" names @?= ["split", "sum-split", "sum-splits"]
      namesLike "sum-splitt" names @?= ["sum-split", "sum-splits"]
  , testCase "matching declarations are listed below their headers" $ do
      let entries =
            declarations . T.unlines $
              [ "module A where",
                "  module B where",
                "    x₁ : ℕ",
                "    y : ℕ",
                "    x₂ : ℕ",
                "  module C where",
                "    z : ℕ",
                "  x₃ : ℕ"
              ]
      map (.line) (select ("x" `T.isPrefixOf`) entries) @?= [1, 2, 3, 5, 8]
  , testCase "an outline lists signatures, headers and private names" $ do
      let entry line column names header private text = Entry {..}
      declarations
        ( T.unlines
            [ "{-# OPTIONS --safe #-}",
              "module Demo {a : Level} where  -- comment",
              "open import Data.Nat using (ℕ)",
              "{- f : ignored",
              "-}",
              "infixl 6 _+_",
              "_+_ _*_ : ℕ → ℕ →",
              "          ℕ",
              "x + y = go x",
              "  where",
              "  go : ℕ → ℕ",
              "  go z = z",
              "private",
              "  helper : ℕ",
              "  helper = 0",
              "record R (A : Set)",
              "  : Set where",
              "  constructor mk",
              "  field f : A",
              "        g : A",
              "open R public using (f) renaming (g to h)"
            ]
        )
        @?= [ entry 2 0 ["Demo"] True False "module Demo {a : Level} where",
              entry 7 0 ["_+_", "_*_"] False False "_+_ _*_ : ℕ → ℕ → ℕ",
              entry 14 2 ["helper"] False True "helper : ℕ",
              entry 16 0 ["R"] True False "record R (A : Set) : Set where",
              entry 18 2 ["mk"] False False "constructor mk",
              entry 19 8 ["f"] False False "f : A",
              entry 20 8 ["g"] False False "g : A",
              entry 21 0 ["f", "h"] False False "open R public using (f) renaming (g to h)"
            ]
  ]
