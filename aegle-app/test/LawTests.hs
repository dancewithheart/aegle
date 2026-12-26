-- | Tests of the search for instances of laws, which needs no database.
module LawTests (lawTests) where

import Aegle.Cli.Laws
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Prelude
import Data.Map.Strict qualified as M
import Test.Tasty
import Test.Tasty.HUnit

-- The operations come first, then the record, then the variables.
lawTests :: [TestTree]
lawTests =
  [ testCase "an extension at a generator" $ found liftη (pis [fn, a] (fold (Var 1) (App (c "[_]") (Var 0)) === App (Var 1) (Var 0))) @?= [["[_]", "fold", "≡"]],
    testCase "the other direction" $ found liftη (pis [fn, a] (App (Var 1) (Var 0) === fold (Var 1) (App (c "[_]") (Var 0)))) @?= [["[_]", "fold", "≡"]],
    testCase "a wrong value" $ found liftη (pis [fn, a, a] (fold (Var 2) (App (c "[_]") (Var 1)) === App (Var 2) (Var 0))) @?= [],
    testCase "fusion with a function in the first argument" $
      found fusion (pis [fn, a, a] (App (App (c "*") (fold (Var 2) (Var 1))) (Var 0) === fold (lam (App (App (c "*") (App (Var 3) (Var 0))) (Var 1))) (Var 1))) @?= [["fold", "≡"]],
    testCase "an operation with its arguments in the other order" $ found liftη (pis [fn, a] (App (App (c "subst") (App (c "var") (Var 0))) (Var 1) === App (Var 1) (Var 0))) @?= [["subst", "var", "≡"]],
    testCase "implicit types are ignored" $
      found composition (pis [U, U, U, Pi "i" (Var 1) (Var 1), Pi "i" (Var 3) (Var 3), Var 4] (App (map' 5 3 (lam (App (Var 3) (App (Var 2) (Var 0))))) (Var 0) === App (map' 4 3 (Var 2)) (App (map' 5 4 (Var 1)) (Var 0)))) @?= [["map", "≡"]],
    testCase "implicit indices are ignored" $
      found relative (pis [o, o, j 1, Pi "i" (j 2) (t' 2)] (foldl' App (c "subst") [Var 3, Var 2, foldl' App (c "var") [Var 3, Var 1], Var 0] === App (Var 0) (Var 1))) @?= [["subst", "var", "≡"]],
    testCase "g in map g is a function" $
      found composition (pis [a, a, a] (App (App (c "*") (App (App (c "*") (Var 2)) (Var 1))) (Var 0) === App (App (c "*") (Var 2)) (App (App (c "*") (Var 1)) (Var 0)))) @?= [],
    testCase "a premise is needed" $ found mono (pis [a, a] (le (h (Var 1)) (h (Var 0)))) @?= [],
    testCase "a premise is found" $ found mono (pis [a, a, le (Var 1) (Var 0)] (le (h (Var 2)) (h (Var 1)))) @?= [["h", "≤"]],
    -- P → (∀ i → P (inl i)) → (∀ j → P (inr j)) → ∀ x → P x
    testCase "elimination" $ eliminated [predicate, Pi "i" a (App (Var 1) (App (c "inl") (Var 0))), Pi "j" a (App (Var 2) (App (c "inr") (Var 0))), a] (App (Var 3) (Var 0)) @?= Just (False, ["inl", "inr"]),
    testCase "induction" $ eliminated [predicate, App (Var 0) (c "zero"), Pi "n" a (Pi "p" (App (Var 2) (Var 0)) (App (Var 3) (App (c "suc") (Var 1)))), a] (App (Var 3) (Var 0)) @?= Just (True, ["zero", "suc"]),
    testCase "a premise about the element is not an elimination" $ eliminated [predicate, a, App (Var 1) (App (c "inl") (Var 0))] (App (Var 2) (Var 1)) @?= Nothing,
    testCase "a premise for a variable is not an elimination" $ eliminated [predicate, Pi "i" a (App (Var 1) (Var 0)), a] (App (Var 2) (Var 0)) @?= Nothing
  ]
  where
    found (Just law) t = map (\env -> sortOn id [x | QName _ _ (Name x) <- M.elems env]) (instances law (statementOf t))
    found Nothing _ = error "not a law"
    eliminated binders t = (\(Elimination cs inductive) -> (inductive, [x | QName _ _ (Name x) <- cs])) <$> elimination (statementOf (pis binders t))
    predicate = Pi "x" a U
    law ops vars t = lawOf "shapes" (pis (ops <> [foldl' App (Opaque (QName "shapes" "S" "IsS")) [Var (Index (length ops - 1 - i)) | i <- [0 .. length ops - 1]]] <> vars) t)
    relation = Pi "x" a (Pi "y" a U)
    -- ≈ η lift | r | g a : lift g (η a) ≈ g a
    liftη = law [relation, fn, fn] [fn, a] (rel 5 (App (App (Var 3) (Var 1)) (App (Var 4) (Var 0))) (App (Var 1) (Var 0)))
    -- ≈ lift | r | φ g u : φ (lift g u) ≈ lift (φ ∘ g) u
    fusion = law [relation, fn] [fn, fn, a] (rel 5 (App (Var 2) (App (App (Var 4) (Var 1)) (Var 0))) (App (App (Var 4) (lam (App (Var 3) (App (Var 2) (Var 0))))) (Var 0)))
    -- ≤ f | r | x y (x ≤ y) : f x ≤ f y
    mono = law [relation, fn] [a, a, rel 4 (Var 1) (Var 0)] (rel 5 (App (Var 4) (Var 2)) (App (Var 4) (Var 1)))
    map' x y g = App (App (App (c "map") (Var x)) (Var y)) g
    -- F ≈ map | r | A B C g h u : map (g ∘ h) u ≈ map g (map h u)
    composition =
      lawOf "shapes" $
        pis
          [Pi "A" U U, Pi "A" U (Pi "x" (App (Var 1) (Var 0)) (Pi "y" (App (Var 2) (Var 1)) U)), Pi "A" U (Pi "B" U (Pi "g" (Pi "i" (Var 1) (Var 1)) (Pi "x" (App (Var 4) (Var 2)) (App (Var 5) (Var 2)))))]
          . pis [foldl' App (Opaque (QName "shapes" "S" "IsF")) [Var 2, Var 1, Var 0], U, U, U, Pi "i" (Var 1) (Var 1), Pi "i" (Var 3) (Var 3), App (Var 8) (Var 4)]
          $ foldl' App (Var 8) [Var 3, App (map'' 5 3 (lam (App (Var 3) (App (Var 2) (Var 0))))) (Var 0), App (map'' 4 3 (Var 2)) (App (map'' 5 4 (Var 1)) (Var 0))]
    -- ≈ pure >>= | r | n m u g : pure u >>= g ≈ g u, for T : O → Set
    relative =
      law
        [Pi "n" o (Pi "x" (t' 0) (Pi "y" (t' 1) U)), Pi "n" o (Pi "u" (j 0) (t' 1)), Pi "n" o (Pi "m" o (Pi "x" (t' 1) (Pi "g" (Pi "i" (j 2) (t' 2)) (t' 2))))]
        [o, o, j 1, Pi "i" (j 2) (t' 2)]
        (foldl' App (Var 7) [Var 2, foldl' App (Var 5) [Var 3, Var 2, foldl' App (Var 6) [Var 3, Var 1], Var 0], App (Var 0) (Var 1)])
    o = c "O"
    j = App (c "J") . Var
    t' = App (c "T") . Var
    map'' x y g = foldl' App (Var 7) [Var x, Var y, g]
    rel i x y = App (App (Var i) x) y
    pis binders t = foldr (Pi "x") t binders
    a = c "A"
    fn = Pi "i" a a
    c = Opaque . QName "demo" "Demo" . Name
    lam = Lam "i"
    h = App (c "h")
    fold f = App (App (c "fold") f)
    s === t = App (App (c "≡") s) t
    le s t = App (App (c "≤") s) t
