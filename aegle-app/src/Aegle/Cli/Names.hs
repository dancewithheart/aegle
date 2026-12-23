-- | Names as they are written, and names like them.
module Aegle.Cli.Names
  ( splitName,
    similarNames,
    namesLike,
  )
where

import Aegle.Prelude
import Data.Char (isAlphaNum, isLetter)
import Data.List qualified as L
import Data.Text qualified as T

-- | @Q.*-comm@ is @*-comm@ qualified by @Q@.
splitName :: T.Text -> (T.Text, T.Text)
splitName w = case T.splitOn "." w of
  parts | length parts > 1, not (any T.null parts) -> (T.intercalate "." (L.init parts), L.last parts)
  _ -> ("", w)

-- | The names most like the given one. The standard library calls naturals m
-- and n, integers i and j, rationals p and q, so variables are renamed first:
-- @q≤p⊔q@ is like @p≤q⊔p@.
similarNames :: Double -> T.Text -> [T.Text] -> [T.Text]
similarNames threshold x ys =
  map snd . sortOn fst $ [(Down s, y) | y <- nubOrd ys, y /= x, let s = similarity (normal x) (normal y), s >= threshold]
  where
    similarity a b = 1 - fromIntegral (distance (T.unpack a) (T.unpack b)) / fromIntegral (max 1 (max (T.length a) (T.length b)))
    distance a b = L.last (foldl' (row a) [0 .. length a] b)
    -- one row of the edit distance table; the first column counts deletions
    row a previous c =
      L.scanl
        (\left (ch, diagonal, above) -> min (left + 1) (min (above + 1) (if ch == c then diagonal else diagonal + 1 :: Int)))
        (sum (take 1 previous) + 1)
        (L.zip3 a previous (drop 1 previous))
    normal = T.concat . rename [] . T.groupBy (\a b -> isAlphaNum a && isAlphaNum b)
    rename seen = \case
      [] -> []
      w : ws
        | T.length w == 1, T.all isLetter w ->
            let seen' = if w `elem` seen then seen else seen <> [w]
             in T.singleton (maybe '?' (toEnum . (+ fromEnum 'a')) (L.elemIndex w seen')) : rename seen' ws
        | otherwise -> w : rename seen ws

-- | The names that contain the given one, shortest first, or else similar names.
namesLike :: T.Text -> [T.Text] -> [T.Text]
namesLike x ys = if null containing then similarNames 0.6 x ys else containing
  where
    containing = sortOn (\y -> (T.length y, y)) [y | y <- nubOrd ys, T.toLower x `T.isInfixOf` T.toLower y]
