{-# LANGUAGE NoStrict #-}

-- | Find the lemmas that apply to a goal and some assumptions.
--
-- In "Aegle.Search.Pattern" the variables of the query stand for terms of the
-- statement. Here it is the other way round: the variables of the lemma stand
-- for terms of the goal, and those of the goal are fixed. This is first-order
-- matching without type checking, so an application can fail to check.
module Aegle.Search.Apply
  ( Application (..),
    applications,
    goalOf,
    headNames,
  )
where

import Aegle.Core.Evaluation
import Aegle.Core.Name
import Aegle.Core.Term (Term (..), freeVars)
import Aegle.Prelude
import Aegle.Search.Pattern
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T

data Application = Application
  { -- | Premises that no assumption proves.
    missing :: [Pattern],
    -- | Positions of the assumptions that prove a premise.
    used :: S.Set Int,
    conclusion :: Pattern,
    -- | The number of constants that the lemma has in common with the goal, or
    -- with the assumptions if there is no goal.
    specific :: Int
  }
  deriving stock (Eq, Show)

-- | The pattern of a query that consists of one statement.
goalOf :: Query -> Maybe Pattern
goalOf q = case q.patterns of
  Whole p : _ -> Just p
  Anywhere p : _ -> Just p
  [] -> Nothing

-- | The names of the relation at the head of a goal.
headNames :: Pattern -> [T.Text]
headNames = \case
  PApp f _ -> headNames f
  PConst c -> nubOrd (map (coerce . (.name)) (S.toList c.denotes))
  _ -> []

-- | The terms that the variables of the lemma stand for.
type Found = M.Map Int Pattern

-- | The best way to apply a lemma. Without a goal, every premise must be proved
-- by an assumption.
applications :: Definitions -> Maybe Pattern -> [Pattern] -> Term -> Maybe Application
applications defs goal assumptions statement =
  listToMaybe . sortOn (\a -> (length a.missing, Down (S.size a.used), Down a.specific)) $ do
    View {..} <- views defs (eval [] statement)
    let depth = length hypotheses
        -- a hypothesis on which a later type depends is an argument, not a premise
        mentioned = S.fromList [d - 1 - i | (d, a) <- hypotheses <> [(depth, conclusion)], Index i <- S.toList (freeVars (quote (Level d) a))]
        premises = [h | h@(i, a) <- hypotheses, i `S.notMember` mentioned, not (isU a)]
        isU = \case VU -> True; _ -> False
        prove (found, used, missing) (d, a) =
          case [(found', S.insert i used, missing) | (i, p) <- zip [0 ..] assumptions, i `S.notMember` used, p' <- sides p, found' <- fit defs depth d p' a found] of
            [] -> [(found, used, (d, a) : missing) | isJust goal]
            proved -> take 4 proved
    found <- maybe [M.empty] (\g -> [f | g' <- sides g, f <- fit defs depth depth g' conclusion M.empty]) goal
    -- a conclusion that is a variable proves anything
    guard (isJust (headConstant conclusion))
    (found', used, missing) <- foldM prove (found, S.empty, []) premises
    guard (isJust goal || not (S.null used))
    let view (d, a) = readBack found' depth d a
        compared = if isJust goal then [conclusion] else map snd premises
    pure Application {missing = map view (reverse missing), conclusion = view (depth, conclusion), specific = sum [visible (readBack M.empty depth depth a) | a <- compared], ..}
  where
    sides p = p : maybeToList (flipEquation p)

headConstant :: Value -> Maybe QName
headConstant v = case splitArgs v of
  (VNe (HOpaque q) SNil, _) -> Just q
  _ -> Nothing

-- | The number of constants outside implicit arguments.
visible :: Pattern -> Int
visible = \case
  PConst _ -> 1
  PApp f xs -> sum (map visible (f : xs))
  PPi _ a b -> visible a + visible b
  PLam _ b -> visible b
  _ -> 0

-- | Fit a value, whose variables below @flexible@ are those of the lemma, to a
-- term of the user.
fit :: Definitions -> Int -> Int -> Pattern -> Value -> Found -> [Found]
fit defs flexible d p v found = case splitArgs v of
  (VNe (HRigid (Level i)) SNil, []) | i < flexible -> case M.lookup i found of
    Just p' -> [found | p == p']
    Nothing -> [M.insert i p found]
  (VNe (HOpaque q) SNil, args) -> case p of
    PConst c | c `covers` q -> [found]
    PApp (PConst c) ps
      | c `covers` q, length args > length ps, isDivision c -> arguments ps (init args) <> arguments ps args
      | c `covers` q, length args >= length ps -> arguments ps args
    PNat n | Just () <- numeral n v -> [found]
    _ -> unfolded
  _ -> unfolded
  where
    unfolded = maybe [] (\v' -> fit defs flexible d p v' found) (unfold defs v)
    -- the arguments that are not shown come first
    arguments ps args = foldM (\f (p', a) -> fit defs flexible d p' a f) found (zip ps (drop (length args - length ps) args))

-- | A type of the lemma in the terms of the user. Variables without a value are
-- shown as ?a, ?b, ….
readBack :: Found -> Int -> Int -> Value -> Pattern
readBack found flexible d v = case splitArgs v of
  (VNe (HRigid (Level i)) SNil, args) -> applied (fromMaybe (unknown i) (M.lookup i found)) (map go args)
  (VNe (HOpaque q) SNil, args) ->
    let x = coerce q.name
        holes = T.count "_" x
        c = Constant x (S.singleton q) M.empty
        shown
          | holes == 0 || length args <= holes = args
          | isDivision c, length args == holes + 1 = init args
          | otherwise = drop (length args - holes) args
     in applied (PConst c) (map go shown)
  _ -> case v of
    VU -> PSet
    VPi _ a b -> PPi "_" (go a) (readBack found flexible (d + 1) (b (var d)))
    VLam _ b -> PLam (letter d) (readBack found flexible (d + 1) (b (var d)))
    _ -> PWild
  where
    go = readBack found flexible d
    applied f = \case [] -> f; args -> PApp f args
    unknown i = PVar (if i < flexible then "?" <> letter i else letter i)
    letter i = T.singleton (toEnum (fromEnum 'a' + i `mod` 26))
