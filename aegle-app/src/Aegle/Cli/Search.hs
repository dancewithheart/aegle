module Aegle.Cli.Search
  ( Aegle.Cli.Search.search,
    searchWith,
    lookupDeclaration,
    compactResults,
    Output (..),
    Lookup (..),
    Command (..),
  )
where

import Aegle.Core.Isomorphism
import Aegle.Core.Name
import Aegle.Core.Term (Unqualified (..))
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Aegle.Search as Search
import Aegle.Search.Term
import Control.Exception
import Data.Text qualified as T
import Hasql.Connection
import Hasql.Connection.Setting
import Prettyprinter
import Prettyprinter.Render.Terminal
import Prettyprinter.Render.Text
import Prettyprinter.Util
import System.Directory
import System.Exit
import System.FilePath
import System.IO

--------------------------------------------------------------------------------

data Command = Command
  { connSetting :: Setting,
    timeout :: Int,
    output :: Output,
    query :: T.Text
  }

--------------------------------------------------------------------------------

data Output = Output
  { json :: Bool,
    limit :: Maybe Int,
    library :: Maybe T.Text
  }

data Lookup = Lookup
  { connSetting :: Setting,
    qualifiedName :: T.Text,
    output :: Output
  }

-- Reserve room for a lookahead row to distinguish truncation from an
-- exact hit count. Keep the existing unbounded human search by default.
displayLimit :: Output -> IO Int
displayLimit Output {..} = do
  let n = fromMaybe (if json then 10 else maxBound - 1) limit
  when (n < 1 || n == maxBound) $ die "--limit must be a positive integer below maxBound"
  pure n

qualified :: QName -> T.Text
qualified (QName _ (ModuleName m) (Name x)) = m <> "." <> x

itemJSON :: LibraryItem -> JSON.Value
itemJSON LibraryItem {..} =
  JSON.object
    [ "library" .= (coerce canonicalName.libName :: T.Text),
      "name" .= qualified canonicalName,
      "kind" .= kindName kind,
      "signature" .= Prettyprinter.Render.Text.renderStrict (layoutCompact (pretty (Unqualified originalSignature))),
      "sourceModule" .= (coerce moduleName :: T.Text),
      "position" .= position
    ]

compactResults :: Int -> [LibraryItem] -> BL.ByteString
compactResults n rows = JSON.encode $
  JSON.object ["results" .= map itemJSON items, "truncated" .= not (null rest)]
  where
    (items, rest) = splitAt n rows

lookupDeclaration :: Lookup -> IO ()
lookupDeclaration Lookup {..} = do
  n <- displayLimit output
  when (any T.null (T.splitOn "." qualifiedName) || not (T.any (== '.') qualifiedName)) $
    die "Expected a qualified declaration such as Data.Nat.Properties.+-comm"
  rows <- withConnect connSetting $ \conn -> lookupItems conn qualifiedName output.library (n + 1)
  if output.json then BL.putStrLn (compactResults n rows) else do
    let (items, rest) = splitAt n rows
    when (null items) $ hPutStrLn stderr "No matching declaration"
    for_ items \LibraryItem {..} ->
      Prettyprinter.Render.Terminal.putDoc $
        pretty (qualified canonicalName) <+> colon <+> pretty (Unqualified originalSignature)
          <> line <> indent 2 (pretty canonicalName.libName <+> pretty moduleName <> "#" <> pretty position) <> line
    unless (null rest) $ hPutStrLn stderr "More matches available"

search :: Command -> IO ()
search Command {..} = do
  n <- displayLimit output
  withConnect connSetting \conn -> do
    runQuery (newDbReader conn) timeout query output n (\err -> putError err >> exitFailure)

searchWith :: DbReader IO -> Int -> T.Text -> IO ()
searchWith dbReader timeout query =
  runQuery dbReader timeout query (Output False Nothing Nothing) maxBound putError

runQuery :: DbReader IO -> Int -> T.Text -> Output -> Int -> (Error -> IO ()) -> IO ()
runQuery dbReader timeout query output n onError = do
  let config = Search.Config dbReader "<interactive>" timeout (not output.json)
  result <- Search.search config query
  for_ (result ^? _Right . #candTimes . _Just) $ writeCandTimes query
  case result of
    Left err -> onError err
    Right r -> do
      let accepted :: Match -> Bool
          accepted m = maybe True (== coerce m.item.canonicalName.libName) output.library
          ranked = sortOn (\m -> (termSize m.solution, m.item.canonicalName, m.item.position)) (filter accepted r.matches)
      if output.json
        then BL.putStrLn (compactResults n (map (.item) ranked))
        else do
          let (shown, rest) = splitAt n ranked
          putResult r {matches = shown}
          unless (null rest) $ hPutStrLn stderr "More matches available"

putResult :: Result -> IO ()
putResult Result {..} =
  Prettyprinter.Render.Terminal.putDoc (doc <> line)
  where
    numMatches = length matches

    doc =
      vsep
        [ numDoc,
          timeDoc,
          case matches of
            [] -> emptyDoc
            _ -> enclose line line matchesDoc
        ]

    numDoc =
      hsep
        [ pretty numMatches,
          plural "item" "items" numMatches,
          reflow "matched in",
          pretty numCands,
          plural "candidate" "candidates" numCands
        ]

    timeDoc = "Took" <+> viaShow time

    matchesDoc =
      concatWith (surround $ line <> line) do
        matchDoc <$> matches

    matchDoc Match {item = LibraryItem {..}, ..} =
      vsep
        [ annotate (bold <> color Green) do
            "∙" <+> pretty canonicalName.moduleName <> "." <> pretty canonicalName.name <+> colon <+> pretty (Unqualified originalSignature),
          indent 2
            $ vsep
            $ catMaybes
              [ Just $ "◦ library        :" <+> pretty canonicalName.libName,
                Just $ "◦ kind           :" <+> pretty (kindName kind),
                case reexportedAs of
                  [] -> Nothing
                  _ -> Just $ "◦ re-exported as :" <+> hsep (punctuate comma $ reexportedAs <&> \name -> pretty name.libName <+> pretty name.moduleName <> "." <> pretty name.name),
                case iso of
                  Refl -> Nothing
                  _ -> Just $ "◦ isomorphism    :" <+> pretty iso,
                case solution of
                  Opaque {} -> Nothing
                  _ -> Just $ "◦ solution       :" <+> pretty (Unqualified solution)
              ]
        ]

kindName :: DefKind -> T.Text
kindName = \case
  DKPostulate -> "postulate"
  DKFunction -> "function"
  DKDatatype -> "data"
  DKRecord -> "record"
  DKConstructor -> "constructor"
  DKPrimitive -> "primitive"


writeCandTimes :: T.Text -> [CandTime] -> IO ()
writeCandTimes query candTimes = do
  cwd <- getCurrentDirectory
  let logDir = cwd </> ".aegle-log" </> "search"
      logFile = logDir </> "candidate-times.log"
  createDirectoryIfMissing True logDir
  let doc =
        vsep
          [ "--------------------------------------------------------------------------------",
            "query:" <+> pretty query,
            "candidate timings, slowest first:",
            indent 2 $ vsep $ candTimeDoc <$> sortOn (Down . (.time)) candTimes
          ]
  withFile logFile AppendMode \hdl ->
    Prettyprinter.Render.Text.hPutDoc hdl (doc <> line)
  where
    candTimeDoc CandTime {name, time, matched} =
      hsep
        [ viaShow time,
          if matched then "matched" else "missed",
          pretty name
        ]

putError :: Error -> IO ()
putError = hPutStrLn stderr . displayException

--------------------------------------------------------------------------------

orDie :: IO (Either String a) -> IO a
orDie m = m >>= either die pure

withConnect :: Setting -> (Connection -> IO r) -> IO r
withConnect connSetting =
  bracket (orDie $ first show <$> acquire [connSetting]) release
