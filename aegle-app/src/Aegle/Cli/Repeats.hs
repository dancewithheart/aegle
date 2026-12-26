-- | Groups of lemmas whose statements are equal up to the names of variables,
-- the direction of equations and one replacement of constants, as JSON.
-- tools/repeated-lemmas reads the proofs and ranks the groups.
module Aegle.Cli.Repeats
  ( Command (..),
    repeats,

    -- * Exported for tests
    canonical,
    isTheorem,
  )
where

import Aegle.Cli.Analogues (Statement (..), statement)
import Aegle.Cli.Search hiding (Command (..))
import Aegle.Core.Name
import Aegle.Core.Term hiding (constants)
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.List (transpose)
import Data.List.NonEmpty qualified as NE
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Hasql.Connection.Setting (Setting)

data Command = Command
  { connSetting :: Setting,
    -- | Smaller statements are left out.
    minSize :: Int
  }

-- | Without variable names, and with the smaller side of each propositional equation first.
canonical :: Term -> Term
canonical = \case
  -- at least the type stands before the sides; a level may too
  App (App h@(App _ _) t) u | Opaque (QName _ _ (Name "_≡_")) <- headOf h -> equation (canonical h) (canonical t) (canonical u)
  App t u -> App (canonical t) (canonical u)
  Pi _ a b -> Pi "_" (canonical a) (canonical b)
  Sigma _ a b -> Sigma "_" (canonical a) (canonical b)
  Lam _ t -> Lam "_" (canonical t)
  Pair t u -> Pair (canonical t) (canonical u)
  Proj1 t -> Proj1 (canonical t)
  Proj2 t -> Proj2 (canonical t)
  t@(Var _; Opaque _; U) -> t
  where
    equation h t u = App (App h (min t u)) (max t u)

-- | Whether the result depends on an argument and is not evidently data: two
-- functions of one type can differ, two proofs of one statement need not.
isTheorem :: Term -> Bool
isTheorem = go (0 :: Int)
  where
    go n = \case
      Pi _ _ b -> go (n + 1) b
      t -> any (< Index n) (freeVars t) && not (isData (headOf t))
    isData = \case
      Opaque (QName _ _ (Name x)) -> x `elem` ["Vec", "Fin", "List", "Carrier", "Vector", "Matrix", "Tensor", "Maybe", "Set"]
      Var _ -> True
      _ -> False

headOf :: Term -> Term
headOf = \case
  App t _ -> headOf t
  t -> t

repeats :: Command -> IO ()
repeats Command {..} = do
  (numbers, groups) <- withConnect connSetting \conn -> foldStatements conn Nothing Nothing [] (NE.singleton []) collect (M.empty, M.empty)
  let names = M.fromList [(i, qualified x) | (x, i) <- M.toList numbers]
      constant i = M.findWithDefault "?" i names
  for_ (M.elems groups) \members@((_, _, _, (theorem, first)) : _) -> do
    let columns = transpose [s.constants | (_, _, _, (_, s)) <- members]
        varying = map ((> 1) . S.size . S.fromList) columns
        vary s = [constant c | (c, True) <- zip s.constants varying]
    when (length (nubOrd [(l, m) | (l, m, _, _) <- members]) > 1) . BL.putStrLn . JSON.encode $
      JSON.object
        [ "size" .= first.size,
          "theorem" .= theorem,
          "fixed" .= [constant c | (c, False) <- zip first.constants varying],
          "members" .= [JSON.object ["library" .= l, "module" .= m, "position" .= p, "name" .= s.name, "vary" .= vary s] | (l, m, p, (_, s)) <- members]
        ]
  where
    collect acc = pure . foldl' add acc . filter wanted
    wanted item = item.kind == DKFunction && isNothing item.copyOf
    add (numbers, groups) item =
      let QName (LibName library) _ (Name x) = item.canonicalName
          s = statement (coerce item.moduleName) x (canonical item.originalSignature)
          (numbers', constants) = mapAccumL number numbers s.constants
          member = (library, s.source, item.position, (isTheorem item.originalSignature, s {constants}))
       in if s.size < minSize then (numbers, groups) else length constants `seq` (numbers', M.insertWith (<>) s.shape [member] groups)
    number numbers x = case M.lookup x numbers of
      Just i -> (numbers, i)
      Nothing -> let i = M.size numbers in (M.insert x i numbers, i :: Int)
