-- | Find modules that develop the same theory for other operations: one may be
-- an instance of the other, or both of a common generalisation.
--
-- Two signs are combined. Modules that declare the same rare names, and
-- statements that differ by one consistent renaming of constants. The renaming
-- also translates the remaining statements of one module, which suggests lemmas
-- that the other lacks. Proofs are not indexed, so a suggestion can be false.
module Aegle.Cli.Analogues
  ( Command (..),
    analogues,

    -- * Exported for tests
    Statement (..),
    Analogue (..),
    statement,
    compareModules,
  )
where

import Aegle.Cli.Names
import Aegle.Cli.Search hiding (Command (..))
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString qualified as BS
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.List.NonEmpty qualified as NE
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Flat (flat)
import Hasql.Connection.Setting (Setting)
import System.Exit
import System.IO

data Command = Command
  { connSetting :: Setting,
    -- | All pairs of modules if absent.
    target :: Maybe T.Text,
    output :: Output
  }

-- | A statement as a shape and the constants that fill its places, in the order
-- of their first occurrence.
data Statement c = Statement
  { source :: T.Text,
    name :: T.Text,
    shape :: BS.ByteString,
    size :: Int,
    constants :: [c]
  }
  deriving stock (Eq, Show)

data Analogue c = Analogue
  { first :: T.Text,
    second :: T.Text,
    score :: Double,
    -- | Rarest first.
    sameNames :: [T.Text],
    -- | From constants of the first module to those of the second, without the
    -- constants that stay the same.
    renaming :: [(c, c)],
    -- | Statements that the renaming relates.
    related :: [(T.Text, T.Text)],
    -- | Statements whose translation is nowhere in the index.
    onlyFirst :: [T.Text],
    onlySecond :: [T.Text]
  }
  deriving stock (Eq, Show)

statement :: T.Text -> T.Text -> Term -> Statement QName
statement source name term = Statement {shape = flat shape, constants = map fst (sortOn snd (M.toList found)), ..}
  where
    (found, size, shape) = go M.empty term
    go seen = \case
      Opaque x ->
        let i = fromMaybe (M.size seen) (M.lookup x seen)
         in (M.insert x i seen, 1 :: Int, Opaque (QName "" "" (Name (T.pack (show i)))))
      Pi _ a b -> two (Pi "_") seen a b
      Sigma _ a b -> two (Sigma "_") seen a b
      App t u -> two App seen t u
      Pair t u -> two Pair seen t u
      Lam _ t -> one (Lam "_") seen t
      Proj1 t -> one Proj1 seen t
      Proj2 t -> one Proj2 seen t
      t@(Var _; U) -> (seen, 1, t)
    one f seen t = let (seen', n, t') = go seen t in (seen', n + 1, f t')
    two f seen t u =
      let (seen', n, t') = go seen t
          (seen'', m, u') = go seen' u
       in (seen'', n + m + 1, f t' u')

-- | The analogues of the given module, or all pairs, best first.
compareModules :: forall c. (Ord c) => Maybe T.Text -> [Statement c] -> [Analogue c]
compareModules target statements =
  sortOn
    (\a -> (Down a.score, a.first, a.second))
    [ a
      | (first, second) <- S.toList (M.keysSet namePairs <> M.keysSet shapePairs),
        let a = analogue first second,
        length a.sameNames >= 3 || length a.related >= 3
    ]
  where
    modules = M.fromListWith (<>) [(s.source, [s]) | s <- statements]
    rarity :: Int -> Double
    rarity n = log (fromIntegral (M.size modules) / fromIntegral n)

    -- names that few modules declare; one or two letters say nothing
    declaring = M.filter ((<= 12) . S.size) $ M.fromListWith (<>) [(s.name, S.singleton s.source) | s <- statements, T.length s.name > 2]
    namePairs = M.fromListWith (<>) [(p, [x]) | (x, ms) <- M.toList declaring, p <- pairs (S.toList ms)]

    -- short statements have few shapes, so equal shapes say nothing
    shapes = M.fromListWith (<>) [(s.shape, [s]) | s <- statements, telling s]
    telling s = s.size >= 14
    shapePairs =
      M.filter ((>= 3) . length) $
        M.fromListWith
          (<>)
          [ ((a.source, b.source), [(a, b)])
            | group <- M.elems shapes,
              length (take 41 group) <= 40,
              a <- group,
              b <- group,
              wanted a.source b.source
          ]
    present = S.fromList [(s.shape, s.constants) | s <- statements, telling s]

    pairs ms = [(a, b) | a <- ms, b <- ms, wanted a b]
    wanted a b = maybe (a < b) (== a) target && a /= b

    analogue first second = Analogue {..}
      where
        sameNames = sortOn (\x -> (Down (nameRarity x), x)) (M.findWithDefault [] (first, second) namePairs)
        nameRarity x = rarity (maybe 1 S.size (M.lookup x declaring))
        candidates = M.findWithDefault [] (first, second) shapePairs
        -- the most frequent correspondences first, each constant once
        (to, from) = foldl' add (M.empty, M.empty) (sortOn (Down . snd) (M.toList votes))
        votes = M.fromListWith (+) [(p, 1 :: Int) | (a, b) <- candidates, p <- S.toList (S.fromList (zip a.constants b.constants))]
        add (there, back) ((c, d), _)
          | M.member c there || M.member d back = (there, back)
          | otherwise = (M.insert c d there, M.insert d c back)
        consistent = M.fromList [((a.name, b.name), a) | (a, b) <- candidates, and [M.lookup c to == Just d | (c, d) <- zip a.constants b.constants]]
        related = M.keys consistent
        renaming = [(c, d) | (c, d) <- M.toList to, c /= d, c `S.member` S.fromList (concatMap (.constants) (M.elems consistent))]
        onlyFirst = untranslated first (map fst related) to
        onlySecond = untranslated second (map snd related) from
        untranslated m known dictionary =
          nubOrd
            [ s.name
              | not (null renaming),
                s <- M.findWithDefault [] m modules,
                telling s,
                s.name `notElem` known,
                Just constants <- [traverse (`M.lookup` dictionary) s.constants],
                constants /= s.constants,
                (s.shape, constants) `S.notMember` present
            ]
        score =
          sum (map nameRarity sameNames)
            + sum [rarity (S.size (S.fromList (map (.source) (M.findWithDefault [] a.shape shapes)))) | a <- M.elems consistent]

analogues :: Command -> IO ()
analogues Command {..} = do
  n <- displayLimit output {limit = output.limit <|> Just 10}
  (numbers, statements) <- withConnect connSetting \conn -> foldStatements conn Nothing Nothing [] (NE.singleton []) collect (M.empty, [])
  let names = M.fromList [(i, x) | (x, i) <- M.toList numbers]
      libraries = M.fromListWith (\_ old -> old) [(m, l) | (l, m) <- map fst statements]
      known = M.keys libraries
  for_ target \m ->
    unless (M.member m libraries) . die . T.unpack $
      "No indexed module " <> m <> " with a lemma. Similar: " <> T.intercalate ", " (take 5 (namesLike m known))
  let ofLibrary m = maybe True (\l -> M.lookup m libraries == Just l) output.library
      own m = M.lookup m libraries `notElem` map Just standard
      accepted a = ofLibrary a.second && (isJust target || own a.first && own a.second)
      (shown, rest) = splitAt n (filter accepted (compareModules target [s | (_, s) <- statements, target == Just s.source || not (olderCopy s.source)]))
      -- a library that keeps older copies prefixes their names, as in Math.Matrix.Krylov
      olderCopy m = "." `T.isPrefixOf` T.dropWhile (/= '.') m && M.member (T.drop 1 (T.dropWhile (/= '.') m)) libraries
      constant i = maybe "?" qualified (M.lookup i names)
  if output.json
    then
      BL.putStrLn . JSON.encode $
        JSON.object
          [ "results"
              .= [ JSON.object
                     [ "modules" .= [a.first, a.second],
                       "sameNames" .= a.sameNames,
                       "renaming" .= [[constant c, constant d] | (c, d) <- a.renaming],
                       "relatedStatements" .= a.related,
                       "suggestedInSecond" .= a.onlyFirst,
                       "suggestedInFirst" .= a.onlySecond
                     ]
                 | a <- shown
                 ],
            "truncated" .= not (null rest)
          ]
    else do
      for_ shown \a -> do
        T.putStrLn $ (if isJust target then "" else a.first <> "  /  ") <> a.second <> "  [" <> M.findWithDefault "" a.second libraries <> "]"
        list ("same names (" <> count a.sameNames <> ")") a.sameNames
        list ("related statements (" <> count a.related <> ")") [if x == y then x else x <> " ~ " <> y | (x, y) <- a.related]
        list "renaming" [constant c <> " → " <> constant d | (c, d) <- a.renaming]
        list ("perhaps also in " <> a.second) a.onlyFirst
        list ("perhaps also in " <> a.first) a.onlySecond
      hPutStrLn stderr $ show (length shown) <> " of " <> show (length shown + length rest) <> " analogues"
  where
    standard = ["standard-library-2.4"] :: [T.Text]
    count xs = T.pack (show (length xs))
    list title xs = unless (null xs) $ T.putStrLn $ "  " <> title <> ": " <> T.intercalate ", " (take 12 xs) <> (if length xs > 12 then ", …" else "")
    -- constants are numbered to keep the whole index in memory
    collect acc = pure . foldl' add acc . filter wanted
    wanted item = item.kind == DKFunction && isNothing item.copyOf && not ("Example" `T.isInfixOf` coerce item.moduleName)
    add (numbers, statements) item =
      let QName (LibName library) _ (Name x) = item.canonicalName
          s = statement (coerce item.moduleName) x item.originalSignature
          (numbers', constants) = mapAccumL number numbers s.constants
          !statements' = ((library, s.source), s {constants}) : statements
       in s.size `seq` length constants `seq` BS.length s.shape `seq` (numbers', statements')
    number numbers x = case M.lookup x numbers of
      Just i -> (numbers, i)
      Nothing -> let i = M.size numbers in (M.insert x i numbers, i :: Int)
