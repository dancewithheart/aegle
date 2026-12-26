-- | Tests of the recognition of laws, which needs no database.
module ShapeTests (shapeTests) where

import Aegle.Cli.Shapes
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Prelude
import Data.Text qualified as T
import Test.Tasty
import Test.Tasty.HUnit

shapeTests :: [TestTree]
shapeTests =
  [ law "homomorphism" [a, a] (h (x + y) === (h x * h y)),
    law "antihomomorphism" [a, a] (h (x + y) === (h y * h x)),
    law "homomorphism" [a, a] ((h x * h y) === h (x + y)),
    law "pointwise homomorphism" [fn, fn] (sum' (lam (app2 "+" (App (Var 2) i) (App (Var 1) i))) === (sum' x + sum' y)),
    law "unit" [] (h (c "0") === c "1"),
    law "pointwise unit" [] (sum' (lam (c "0")) === c "0"),
    law "scaling" [fn, a] (sum' (lam (app2 "*" (Var 1) (App (Var 2) i))) === (y * sum' x)),
    law "exchange" [c "Matrix"] (sum' (lam (sum' (lam (App (App (Var 2) (Var 1)) (Var 0))))) === sum' (lam (sum' (lam (App (App (Var 2) (Var 0)) (Var 1)))))),
    law "splitting" [fn, a, a] (App (App (c "S") (x + y)) f3 === (App (App (c "S") x) f3 + App (App (c "S") y) (lam (App (Var 3) (app2 "+" (Var 2) i))))),
    law "splitting" [fn] (sum' y === (sum' (lam (App (Var 1) (App (c "left") i))) + sum' (lam (App (Var 1) (App (c "right") i))))),
    law "map composition" [a, fn, fn] (m (Var 0) (m (Var 1) (Var 2)) === m (lam (App (Var 1) (App (Var 2) i))) (Var 2)),
    law "contramap composition" [fn, fn, a] (m (Var 2) (m (Var 1) (Var 0)) === m (lam (App (Var 2) (App (Var 3) i))) (Var 0)),
    law "bimap composition" [fn, fn, fn, fn, a] (m2 (Var 4) (Var 3) (m2 (Var 2) (Var 1) (Var 0)) === m2 (lam (App (Var 5) (App (Var 3) i))) (lam (App (Var 4) (App (Var 2) i))) (Var 0)),
    law "dimap composition" [fn, fn, fn, fn, a] (m2 (Var 4) (Var 3) (m2 (Var 2) (Var 1) (Var 0)) === m2 (lam (App (Var 3) (App (Var 5) i))) (lam (App (Var 4) (App (Var 2) i))) (Var 0)),
    some' "bind associativity" [fn, fn, a] (m (Var 2) (m (Var 1) (Var 0)) === m (lam (m (Var 3) (App (Var 2) i))) (Var 0)),
    law "bind left identity" [fn, a] (m (Var 1) (App (c "pure") (Var 0)) === App (Var 1) (Var 0)),
    law "naturality" [fn, a] (h (m (Var 1) (Var 0)) === App (App (c "M'") (Var 1)) (h (Var 0))),
    law "join associativity" [a] (h (m (c "h") y) === h (h y)),
    some' "lens get-put" [a, a] (app2 "get" (Var 1) (put (Var 1) (Var 0) y') === y'),
    some' "lens put-get" [a, a] (put (Var 1) (app2 "get" (Var 1) (Var 0)) (Var 0) === y),
    law "lens put-put" [a, a, a, a] (put (Var 3) (Var 2) (put (Var 3) (Var 1) (Var 0)) === put (Var 3) (Var 2) (Var 0)),
    none "maps composed in the wrong way" [fn, fn, fn, a] (m (Var 3) (m (Var 2) (Var 0)) === m (lam (App (Var 2) (App (Var 3) i))) (Var 0)),
    law "map identity" [a] (m (lam i) y === y),
    law "congruence" [a, a, x' "\8776" 1 0] (App (App (c "\8776") (h (Var 2))) (h (Var 1))),
    law "pointwise congruence" [fn, fn, Pi "i" a (App (App (c "\8776") (App (Var 2) i)) (App (Var 1) i))] (App (App (c "\8776") (sum' (Var 2))) (sum' (Var 1))),
    law "inverse" [a] (h (k y) === y),
    testCase "each of two commuting maps is reported" $ map (.operation) (recognise (pis [a] (h (k y) === k (h y)))) @?= map (Just . QName "demo" "Demo") ["h", "k"],
    law "inverse" [Pi "i" (c "\8469") a, a] (App (h (k y')) i === App y' i),
    law "exchange" [c "Matrix", a, a] (list (lam (list (lam (App (App (Var 4) (Var 1)) (Var 0))) (Var 1))) (Var 1) === list (lam (list (lam (App (App (Var 4) (Var 0)) (Var 1))) (Var 2))) (Var 0)),
    law "pointwise unit" [fn, Pi "i" a (App (App (c "\8776") (App (Var 1) i)) (c "0"))] (sum' (Var 1) === c "0"),
    law "map composition" [a, fn, fn] (m (Var 0) (m (Var 1) (Var 2)) === m (foldl App (opaque "Function.Base" "_\8728_") [a, a, a, lam (lam (App (Var 2) i)), Var 1]) (Var 2)),
    none "a value of closed terms" [] (App (App (c "+") (c "0")) (c "0") === c "0"),
    law "commutativity" [a, a] ((x + y) === (y + x)),
    law "identity element" [a] ((c "0" + y) === y),
    none "a computation" [] (h (App (c "+") (c "2")) === App (c "+") (c "3")),
    none "a law with a wrong side" [a, a] (h (x + y) === (h x * h x)),
    none "an unrelated premise" [a, a, a, x' "\8776" 1 0] (App (App (c "\8776") (h (Var 3))) (h (Var 2)))
  ]
  where
    law expected binders t = testCase (T.unpack expected) $ map (.law) (recognise (pis binders t)) @?= [expected]
    some' expected binders t = testCase (T.unpack expected) $ assertBool "not found" (expected `elem` map (.law) (recognise (pis binders t)))
    none title binders t = testCase title $ map (.law) (recognise (pis binders t)) @?= []
    pis binders t = foldr (Pi "x") t binders
    (x, y, i, f3) = (Var 1, Var 0, Var 0, Var 2)
    a = c "A"
    fn = Pi "i" (c "\8469") a
    y' = Var 1
    list f = App (App (c "sumL") f)
    opaque l = Opaque . QName "standard-library" l . Name
    c = Opaque . QName "demo" "Demo" . Name
    lam = Lam "i"
    h = App (c "h")
    k = App (c "k")
    m f = App (App (c "M") f)
    m2 f g = App (App (App (c "M") f) g)
    put i' v s' = App (App (App (c "put") i') v) s'
    sum' = App (c "sum")
    app2 o s = App (App (c o) s)
    x' o j l = App (App (c o) (Var j)) (Var l)
    s + t = app2 "+" s t
    s * t = app2 "*" s t
    s === t = app2 "\8801" s t
