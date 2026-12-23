-- | Find declarations by pattern. See "Aegle.Search.Pattern".
module Aegle.Cli.Find (find, findItems) where

import Aegle.Cli.Search
import Aegle.Cli.Source
import Aegle.Core.Term (Unqualified (..))
import Aegle.Database.Backend
import Aegle.Core.Name (ModuleName (..), QName (..))
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding (find, (.=))
import Aegle.Search.Pattern
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.List.NonEmpty qualified as NE
import Data.Text qualified as T
import Hasql.Connection (Connection)
import Prettyprinter
import Prettyprinter.Render.Text
import System.Exit
import System.IO
import System.Timeout qualified as Timeout

find :: Command -> IO ()
find Command {..} = do
  n <- displayLimit output {limit = output.limit <|> Just 10}
  result <- withConnect connSetting \conn -> timeout' $ findItems conn output.library query
  (pattern_, matches) <- either (die . displayException) pure result
  readSource <- sourceReader
  let (shown, rest) = splitAt n (groupCopies snd matches)
      total = length shown + length rest
      readAs = render (pretty pattern_)
  sources <- for shown (readSource . snd . fst)
  if output.json
    then
      BL.putStrLn . JSON.encode $
        JSON.object
          [ "readAs" .= readAs,
            "results"
              .= [ JSON.object (itemJSON item others <> sourceJSON source <> ["reversed" .= True | rank.reversed])
                 | (((rank, item), others), source) <- zip shown sources
                 ],
            "total" .= total,
            "truncated" .= not (null rest)
          ]
    else do
      hPutStrLn stderr $ T.unpack $ "Pattern: " <> readAs
      for_ (zip shown sources) \(((rank, item), others), source) ->
        putStr . T.unpack . render $
          pretty (qualified item.canonicalName)
            <> (if rank.reversed then "  (sides exchanged)" else mempty)
            <> line
            <> location item
            <> maybe (indent 2 (pretty (Unqualified item.originalSignature)) <> line) sourceDoc source
            <> (if null others then mempty else indent 2 ("copies:" <+> hsep (punctuate comma (pretty . qualified <$> others))) <> line)
      hPutStrLn stderr $
        show (length shown) <> " of " <> show total <> " matches"
          <> (if total == 0 then "; statements above " <> show (maxStatementBytes `div` 1000) <> " kB are not searched" else "")
  where
    timeout' m = Timeout.timeout timeout m >>= maybe (die "Timeout. Add a definition to the pattern, or use --library.") pure
    render :: Doc ann -> T.Text
    render = renderStrict . layoutPretty (LayoutOptions Unbounded)

-- | The matching declarations, best first. Those from modules of examples, named
-- @…Example@, come last.
findItems :: Connection -> Maybe T.Text -> T.Text -> IO (Either PatternError (Query, [(Rank, LibraryItem)]))
findItems conn library query = do
  names <- namesWithParts conn (queryWords query)
  definitions <- smallDefinitions conn
  for (parsePatterns definitions [KnownName x path q | (x, path, q) <- names] query) \parsed -> do
    let unfolded = unfoldQuery parsed
        rankOf item = matchQuery definitions parsed item.originalSignature <|> matchQuery definitions unfolded item.originalSignature
        step found items = do
          let new = [(rank, item) | item <- items, Just rank <- [rankOf item]]
          pure $! foldl' (flip (:)) found new
    matches <- foldStatements conn library parsed.names (NE.nub (requiredNames parsed NE.:| [requiredNames unfolded])) step []
    pure (parsed, sortOn (\(rank, item) -> (inExample item.canonicalName, rank, item.canonicalName)) matches)
  where
    inExample q = "Example" `T.isInfixOf` coerce q.moduleName
