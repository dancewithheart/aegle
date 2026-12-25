-- | Find lemmas by what they need and what they prove. See "Aegle.Search.Apply".
module Aegle.Cli.Apply (Command (..), apply) where

import Aegle.Cli.Search hiding (Command (..))
import Aegle.Core.Name
import Aegle.Core.Term (constants)
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Aegle.Search.Apply
import Aegle.Search.Pattern
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.List.NonEmpty qualified as NE
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Hasql.Connection.Setting (Setting)
import Prettyprinter
import Prettyprinter.Render.Text
import System.Exit
import System.IO
import System.Timeout qualified as Timeout

data Command = Command
  { connSetting :: Setting,
    goal :: Maybe T.Text,
    assumptions :: [T.Text],
    -- | Names that the statement must mention.
    about :: [T.Text],
    output :: Output
  }

apply :: Command -> IO ()
apply Command {..} = do
  n <- displayLimit output {limit = output.limit <|> Just 10}
  when (isNothing goal && null assumptions) $ die "Give a GOAL, or an assumption with --have"
  found <- withConnect connSetting \conn -> do
    let texts = maybeToList goal <> assumptions
    names <- namesWithParts conn (concatMap queryWords texts <> about)
    definitions <- smallDefinitions conn
    let known = [KnownName x path q | (x, path, q) <- names]
        parse t = parsePatterns definitions known ("⊢ " <> t) >>= maybe (Left SyntaxError) Right . goalOf
        orDie = either (die . displayException) pure
    goal' <- traverse (orDie . parse) goal
    assumptions' <- traverse (orDie . parse) assumptions
    let heads = maybe (map headNames assumptions') (pure . headNames) goal'
        -- ℕ is defined as Nat
        abouts = [nubOrd (x : [coerce q.name | (y, _, q) <- names, y == x]) | x <- about]
        groups = [xs : abouts | xs <- heads, not (null xs)]
        mentions item = null about || all (any (`S.member` S.map (coerce . (.name)) (constants item.originalSignature))) abouts
        step acc items = pure $! foldl' (flip (:)) acc [(key item a, item, a) | item <- items, not ("Example" `T.isInfixOf` qualified item.canonicalName), mentions item, Just a <- [applications definitions goal' assumptions' item.originalSignature]]
    alternatives <- maybe (die "The goal needs a relation or a function at its head") pure (NE.nonEmpty groups)
    Timeout.timeout 60_000_000 (foldStatements conn output.library Nothing [] alternatives step [])
      >>= maybe (die "Timeout. Use --about NAME or --library.") (pure . withoutOlderCopies . nubOrdOn (\(_, item, a) -> (fromMaybe item.canonicalName item.copyOf, a.conclusion, a.missing)) . sortOn (\(k, _, _) -> k))
  let (shown, rest) = splitAt n found
  if output.json
    then
      BL.putStrLn . JSON.encode $
        JSON.object
          [ "results"
              .= [ JSON.object (itemJSON item [] <> ["proves" .= render a.conclusion, "missing" .= map render a.missing, "usedAssumptions" .= [assumptions !! i | i <- S.toList a.used]])
                 | (_, item, a) <- shown
                 ],
            "truncated" .= not (null rest)
          ]
    else do
      for_ shown \(_, item, a) -> do
        T.putStrLn $ qualified item.canonicalName <> "  [" <> coerce item.canonicalName.libName <> "]"
        T.putStrLn $ "  proves " <> render a.conclusion
        for_ (S.toList a.used) \i -> T.putStrLn $ "  uses   " <> assumptions !! i
        for_ a.missing \p -> T.putStrLn $ "  needs  " <> render p
      hPutStrLn stderr $ show (length shown) <> " of " <> show (length found) <> " lemmas"
  where
    -- a long premise is seldom what one wants to prove next
    large t = T.length t `div` 60
    render :: Pattern -> T.Text
    render = renderStrict . layoutPretty (LayoutOptions Unbounded) . pretty
    -- agda-math keeps older copies of modules under the prefix Math
    withoutOlderCopies found = filter (\(_, item, _) -> maybe True (`S.notMember` present) (T.stripPrefix "Math." (qualified item.canonicalName))) found
      where
        present = S.fromList [qualified item.canonicalName | (_, item, _) <- found]
    -- Agreement with the shape of the goal and assumptions that are used
    -- make up for premises that remain.
    key item a = (3 * length a.missing + sum (map (large . render) a.missing) - 2 * S.size a.used - 2 * a.specific, length a.missing, item.canonicalName)
