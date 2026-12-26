-- | Terms of statements: heads, arguments, substitution and a normal form.
module Aegle.Cli.Term
  ( normalise,
    isEquality,
    constant,
    headName,
    sameHead,
    spine,
    arguments,
    under,
    etaApp,
    etaLam,
    beta,
    rename,
  )
where

import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Prelude
import Data.Set qualified as S
import Data.Text qualified as T

isEquality :: Term -> Bool
isEquality relation = case spine relation of
  (Opaque (QName _ _ (Name x)), _) -> any (`T.isInfixOf` x) ["≡", "≈", "≋", "≗", "≐", "≃", "≅", "∼", "≑", "＝", "Id", "htpy", "eq"]
  (Var _, _) -> True
  _ -> False

-- | Is the term a constant, such as 0# of a ring, given the variables that are
-- parameters? A term computed from closed terms, such as + 3, is not one:
-- f 2 = 3 is a computation, not a law.
constant :: S.Set Index -> Term -> Bool
constant ps c = case spine c of
  (Opaque _, args) -> all (fromParameters ps) args
  _ -> False

fromParameters :: S.Set Index -> Term -> Bool
fromParameters ps t = case spine t of
  (Var i, _) -> i `S.member` ps
  (Opaque _, args@(_ : _)) -> all (fromParameters ps) args
  _ -> False

headName :: Term -> Maybe QName
headName t = case spine t of
  (Opaque x, _) -> Just x
  (Lam _ b, []) -> headName b
  _ -> Nothing

sameHead :: Term -> Term -> Bool
sameHead s t = isJust (headName s) && headName s == headName t

spine :: Term -> (Term, [Term])
spine t = let AppView h args = appView t in (h, args)

-- | The arguments of the outermost operation, each with the term around it.
arguments :: Term -> [(Term, Term -> Term)]
arguments = \case
  App f x -> (x, App f) : [(y, \u -> App (c u) x) | (y, c) <- arguments f]
  _ -> []

-- | The body of a function, for the variable 0.
under :: Term -> Term
under = \case
  Lam _ t -> t
  f -> App (weakenBy 1 f) (Var 0)

-- | Apply a term, which is already in the scope of the variable 0, to it.
etaApp :: Term -> Term
etaApp = \case
  Lam _ t -> rename (\d i -> if i > d then i - 1 else i) t
  f -> App f (Var 0)

etaLam :: Term -> Term
etaLam = \case
  App f (Var 0) | 0 `S.notMember` freeVars f -> strengthen f
  t -> Lam "_" t

-- | Application, with one step of reduction.
beta :: Term -> Term -> Term
beta f v = case f of
  Lam _ b -> strengthen (b `after` weakenBy 1 v)
  _ -> App f v

-- | g x after replacing x, the variable 0, by the given term.
after :: Term -> Term -> Term
after g u = go 0 g
  where
    go d = \case
      Var i | i == Index d -> weakenBy d u
      t@(Var _; Opaque _; U) -> t
      Pi x a b -> Pi x (go d a) (go (d + 1) b)
      Lam x t -> Lam x (go (d + 1) t)
      App t v -> App (go d t) (go d v)
      Sigma x a b -> Sigma x (go d a) (go (d + 1) b)
      Pair t v -> Pair (go d t) (go d v)
      Proj1 t -> Proj1 (go d t)
      Proj2 t -> Proj2 (go d t)

-- | Remove the unused variable 0 from the scope.
strengthen :: Term -> Term
strengthen = weakenBy (-1)

rename :: (Index -> Index -> Index) -> Term -> Term
rename f = go 0
  where
    go d = \case
      Var i -> Var (f d i)
      t@(Opaque _; U) -> t
      Pi x a b -> Pi x (go d a) (go (d + 1) b)
      Lam x t -> Lam x (go (d + 1) t)
      App t u -> App (go d t) (go d u)
      Sigma x a b -> Sigma x (go d a) (go (d + 1) b)
      Pair t u -> Pair (go d t) (go d u)
      Proj1 t -> Proj1 (go d t)
      Proj2 t -> Proj2 (go d t)

-- | Without names of variables and with functions in their shortest form.
normalise :: Term -> Term
normalise = \case
  t@(Var _; Opaque _; U) -> t
  Pi _ a b -> Pi "_" (normalise a) (normalise b)
  Lam _ t -> etaLam (normalise t)
  App t u -> case App (normalise t) (normalise u) of
    v | (Opaque (QName _ "Function.Base" (Name x)), args) <- spine v -> case args of
      -- composition has three implicit types, and its first function has an implicit argument
      _ : _ : _ : g : f : rest | x `elem` ["_∘_", "_∘′_"] ->
        let g' = if x == "_∘_" then etaApp (weakenBy 1 g) else weakenBy 1 g
         in foldl' beta (etaLam (beta g' (etaApp (weakenBy 1 f)))) rest
      _ : rest | x == "id" -> foldl' beta (Lam "_" (Var 0)) rest
      _ -> v
    App f v -> beta f v
    v -> v
  Sigma _ a b -> Sigma "_" (normalise a) (normalise b)
  Pair t u -> Pair (normalise t) (normalise u)
  Proj1 t -> Proj1 (normalise t)
  Proj2 t -> Proj2 (normalise t)
