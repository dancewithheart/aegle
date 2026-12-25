-- | Find declarations by pattern. See "Aegle.Search.Pattern".
module Aegle.Cli.Find (find, findItems) where

import Aegle.Cli.Search
import Aegle.Cli.Source
import Aegle.Core.Term (Unqualified (..), constants)
import Aegle.Database.Backend
import Aegle.Core.Name (ModuleName (..), Name (..), QName (..))
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding (find, (.=))
import Aegle.Search.Pattern
import Control.Concurrent.Async (async, wait)
import Control.Exception (evaluate)
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.Char (isAlphaNum)
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.Int (Int64)
import Data.List.NonEmpty qualified as NE
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Hasql.Connection (Connection)
import Prettyprinter
import Prettyprinter.Render.Text
import System.Exit
import System.IO
import System.Timeout qualified as Timeout

find :: Command -> IO ()
find Command {..} = do
  n <- displayLimit output {limit = output.limit <|> Just 10}
  (result, miss, similar) <- withConnect connSetting \conn -> do
    result <- timeout' $ findOrExplain conn output.library query
    miss <- case result of
      Right (pattern_, [], mentioned) -> Timeout.timeout 10_000_000 $ explainMiss conn output.library pattern_ mentioned
      _ -> pure Nothing
    -- a word of the query may be a part of a longer name
    let similarTo ws = fmap (fromMaybe "") $ Timeout.timeout 10_000_000 $ similarNames conn ws
        similarModules ws = fmap (foldMap fst) $ Timeout.timeout 10_000_000 $ similarModulesAndNames conn ws
    similar <- case (result, miss) of
      (Left (UnknownNames ws), _) -> similarTo ws
      (_, Just m) | not (null m.names) -> similarTo (T.filter (/= '_') . snd . T.breakOnEnd "." <$> m.names)
      -- NAME, NAME: the subject may have its own module
      _ | ws@(_ : _ : _) <- T.strip <$> T.splitOn "," query, all (T.all isAlphaNum) ws -> similarModules ws
      _ -> pure ""
    pure (result, miss, similar)
  (pattern_, matches, _) <- either (\e -> die (displayException e <> "\n" <> T.unpack similar)) pure result
  readSource <- sourceReader
  let (shown, rest) = splitAt n (groupCopies snd matches)
      total = length shown + length rest
      readAs = render (pretty pattern_)
  sources <- for shown (readSource . snd . fst)
  if output.json
    then
      BL.putStrLn . JSON.encode $
        JSON.object $
          [ "readAs" .= readAs,
            "results"
              .= [ JSON.object (itemJSON item others <> sourceJSON source <> ["reversed" .= True | rank.reversed] <> ["operandsExchanged" .= True | rank.commuted])
                 | (((rank, item), others), source) <- zip shown sources
                 ],
            "total" .= total,
            "truncated" .= not (null rest)
          ]
            <> foldMap (\m -> ["mentionSameNames" .= map (qualified . (.canonicalName)) m.closest, "largeStatements" .= map qualified m.large, "libraries" .= m.libraries]) miss
    else do
      hPutStrLn stderr $ T.unpack $ "Pattern: " <> readAs
      for_ (zip shown sources) \(((rank, item), others), source) ->
        putStr . T.unpack . render $
          pretty (qualified item.canonicalName)
            <> (if rank.reversed then "  (sides exchanged)" else mempty)
            <> (if rank.commuted then "  (operands exchanged)" else mempty)
            <> line
            <> location item
            <> maybe (indent 2 (pretty (Unqualified item.originalSignature)) <> line) sourceDoc source
            <> (if null others then mempty else indent 2 ("copies:" <+> hsep (punctuate comma (pretty . qualified <$> others))) <> line)
      hPutStrLn stderr $
        show (length shown) <> " of " <> show total <> " matches"
      when (isNothing miss) $ T.hPutStr stderr similar
      for_ miss \Miss {..} -> do
        unless (null names) $
          T.putStrLn $
            if mentions == 0
              then "No statement mentions all of " <> T.intercalate ", " names <> "."
              else T.pack (show mentions) <> (if mentions == 1 then " statement mentions " else " statements mention ") <> T.intercalate ", " names <> ". The shortest:"
        for_ closest \item ->
          readSource item >>= T.putStr . render . \source ->
            pretty (qualified item.canonicalName) <> line <> location item
              <> maybe (indent 2 (pretty (Unqualified item.originalSignature)) <> line) sourceDoc source
        unless (null large) $
          T.putStrLn $ "Not compared, because their statements are too large and may mention these names: " <> T.intercalate ", " (qualified <$> large)
        T.putStrLn $ "Searched: " <> T.intercalate ", " libraries <> "."
        when (missing > 0) $
          T.putStrLn $ T.pack (show missing) <> " modules are not indexed; `aegle status` lists them. Search their sources with `rg`."
        T.putStr similar
        T.putStrLn "Try the conclusion only (⊢ …), or fewer names. `aegle lookup WORD` finds names that contain a word."
  where
    timeout' m = Timeout.timeout timeout m >>= maybe (die "Timeout. Add a definition to the pattern, or use --library.") pure
    render :: Doc ann -> T.Text
    render = renderStrict . layoutPretty (LayoutOptions Unbounded)

-- | The modules that contain all of the words in their name, and the names that contain one of them.
similarNames :: Connection -> [T.Text] -> IO T.Text
similarNames conn ws = uncurry (<>) <$> similarModulesAndNames conn ws

similarModulesAndNames :: Connection -> [T.Text] -> IO (T.Text, T.Text)
similarModulesAndNames conn ws = do
  (modules, names) <- if null long then pure ([], []) else namesContaining conn 8 long
  pure (list "Modules" "" modules, list "Names" (if length long > 1 then "one of " else "") names)
  where
    long = filter ((> 2) . T.length) ws
    list what oneOf xs = if null xs then "" else what <> " that contain " <> oneOf <> T.intercalate ", " long <> ": " <> T.intercalate ", " xs <> "\n"

-- | What to tell about a pattern without matches.
data Miss = Miss
  { -- | The definitions in the pattern.
    names :: [T.Text],
    -- | The number of statements that mention all of them.
    mentions :: Int,
    closest :: [LibraryItem],
    -- | Declarations with statements above 'maxStatementBytes' that contain the names.
    large :: [QName],
    libraries :: [T.Text],
    -- | The number of modules that are not indexed.
    missing :: Int64
  }

explainMiss :: Connection -> Maybe T.Text -> Query -> Mentions -> IO Miss
explainMiss conn library query found = do
  let groups = requiredNames query
  -- the search has read only the declarations whose names contain the given words
  Mentions mentions closest <-
    if null query.names || null groups
      then pure found
      else foldStatements conn library Nothing [] (NE.singleton groups) (\acc items -> evaluate (acc <> mentionsOf query items)) mempty
  large <- if null groups then pure [] else largeStatements conn library groups 3
  (libraries, missing) <- coverage conn
  pure Miss {names = concatMap (take 1) groups, libraries = maybe libraries pure library, closest = snd <$> closest, ..}

-- | The number of statements that mention all names of a query, and the three
-- best of them with their keys.
data Mentions = Mentions Int [((Bool, Int, Int), LibraryItem)]

instance Semigroup Mentions where
  Mentions m xs <> Mentions n ys = Mentions (m + n) (take 3 (sortOn fst (xs <> ys)))

instance Monoid Mentions where
  mempty = Mentions 0 []

mentionsOf :: Query -> [LibraryItem] -> Mentions
mentionsOf query items
  | null groups = mempty
  | otherwise = Mentions (length new) (take 3 (sortOn fst [(key item, item) | item <- new]))
  where
    groups = requiredNames query
    names = concatMap (take 1) groups
    new = [item | item <- items, isNothing item.copyOf, mentionsAll item]
    mentioned item = S.map (coerce . (.name)) (constants item.originalSignature)
    mentionsAll item = all (any (`S.member` mentioned item)) groups
    -- `_-_` can also stand for `_∸_`; prefer the names as written
    otherNames item = length (filter (`S.notMember` mentioned item) names)
    key item = (inExample item.canonicalName, otherNames item, T.length (T.pack (show (pretty item.originalSignature))))

-- | Examples are listed after other declarations.
inExample :: QName -> Bool
inExample q = "Example" `T.isInfixOf` coerce q.moduleName

-- | The matching declarations, best first. Those from modules of examples, named
-- @…Example@, come last.
findItems :: Connection -> Maybe T.Text -> T.Text -> IO (Either PatternError (Query, [(Rank, LibraryItem)]))
findItems conn library query = fmap (\(parsed, matches, _) -> (parsed, matches)) <$> findOrExplain conn library query

-- | 'findItems', and the statements that mention the same names, which are
-- counted only if nothing matches.
findOrExplain :: Connection -> Maybe T.Text -> T.Text -> IO (Either PatternError (Query, [(Rank, LibraryItem)], Mentions))
findOrExplain conn library query = do
  names <- namesWithParts conn (queryWords query)
  definitions <- smallDefinitions conn
  for (parsePatterns definitions [KnownName x path q | (x, path, q) <- names] query) \parsed -> do
    found <- newIORef False
    let matching variants items = [(rank, item) | item <- items, Just rank <- [asum [matchQuery definitions v item.originalSignature | v <- candidates]]]
          where
            candidates = concat [[v, unfoldQuery v] | v <- variants]
        commuted = commutedQueries parsed
        -- The batches are matched concurrently. Reading and decoding take most
        -- of the time, so everything that a search without matches needs is
        -- computed in the same pass, until some batch contains a match.
        step started items = do
          running <- async do
            let asWritten = matching [parsed] items
            unless (null asWritten) $ writeIORef found True
            _ <- evaluate (length asWritten)
            skip <- readIORef found
            if skip
              then pure (asWritten, [], mempty)
              else do
                let exchanged = matching commuted items
                    mentions@(Mentions n closest) = mentionsOf parsed items
                _ <- evaluate (length exchanged)
                _ <- evaluate n
                _ <- evaluate (length closest)
                pure ([], exchanged, mentions)
          pure (running : started)
    batches <- foldStatements conn library Nothing parsed.names (NE.nub (requiredNames parsed NE.:| [requiredNames (unfoldQuery parsed)])) step []
    (asWritten, exchanged, mentions) <- mconcat <$> traverse wait batches
    -- `m < suc (m / n) * n` also finds `n < d * suc (n / d)`, but only if nothing matches as written
    let matches = if null asWritten then first (\rank -> rank {commuted = True}) <$> exchanged else asWritten
    pure (parsed, sortOn (\(rank, item) -> (inExample item.canonicalName, rank, item.canonicalName)) matches, mentions)
