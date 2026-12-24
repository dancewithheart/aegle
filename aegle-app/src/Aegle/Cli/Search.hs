module Aegle.Cli.Search
  ( Aegle.Cli.Search.search,
    searchWith,
    lookupDeclaration,
    dependencies,
    uses,
    compactResults,
    displayLimit,
    itemJSON,
    sourceJSON,
    qualified,
    location,
    sourceDoc,
    withConnect,
    Output (..),
    Lookup (..),
    Command (..),
  )
where

import Aegle.Cli.Names
import Aegle.Cli.Scan (Hit (..), scan)
import Aegle.Cli.Scan qualified as Scan
import Aegle.Cli.Source
import Aegle.Core.Isomorphism
import Aegle.Core.Name
import Aegle.Core.Term (Unqualified (..), constants)
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.Aeson.Types qualified as JSON (Pair)
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.Set qualified as S
import Aegle.Search as Search
import Aegle.Search.Term
import Control.Exception
import Data.Map.Strict qualified as M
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

itemJSON :: LibraryItem -> [QName] -> [JSON.Pair]
itemJSON LibraryItem {..} others =
    [ "library" .= (coerce canonicalName.libName :: T.Text),
      "name" .= qualified canonicalName,
      "kind" .= kindName kind,
      "signature" .= Prettyprinter.Render.Text.renderStrict (layoutCompact (pretty (Unqualified originalSignature))),
      "sourceModule" .= (coerce moduleName :: T.Text),
      "position" .= position
    ]
      <> ["copies" .= map nameJSON others | not (null others)]

-- | The declaration as written, if its source is available.
sourceJSON :: Maybe Source -> [JSON.Pair]
sourceJSON = foldMap \Source {..} ->
  ["source" .= declaration] <> ["modules" .= modules | not (null modules)]

compactResults :: Int -> [LibraryItem] -> BL.ByteString
compactResults n rows = encodeResults n [(row, [], Nothing) | row <- rows]

encodeResults :: Int -> [(LibraryItem, [QName], Maybe Source)] -> BL.ByteString
encodeResults n rows = JSON.encode $
  JSON.object
    [ "results" .= [JSON.object (itemJSON item others <> sourceJSON source) | (item, others, source) <- items],
      "truncated" .= not (null rest)
    ]
  where
    (items, rest) = splitAt n rows

-- | Results of a source scan are marked, since they are not indexed.
encodeHits :: Int -> [Hit] -> BL.ByteString
encodeHits n hits = JSON.encode $
  JSON.object
    [ "results" .= [JSON.object (["name" .= Scan.qualifiedName h, "file" .= h.file, "line" .= h.line, "indexed" .= False] <> sourceJSON (Just h.source)) | h <- take n hits],
      "truncated" .= not (null (drop n hits))
    ]

lookupDeclaration :: Lookup -> IO ()
lookupDeclaration Lookup {..} = do
  n <- displayLimit output
  when (any T.null (T.splitOn "." qualifiedName)) $
    die "Expected a name such as +-comm or Data.Nat.Properties.+-comm"
  let (qualifier, unqualified) = splitName qualifiedName
  (rows, others) <- withConnect connSetting $ \conn -> do
    -- a name without a module can be common: list the most imported modules first
    rows <-
      if T.null qualifier
        then do
          found <- lookupItems conn qualifiedName output.library (max 200 (min (n + 1) 10000))
          importers <- if length found > 1 then moduleImporters conn (nubOrd [coerce r.moduleName | r <- found]) else pure mempty
          let key r = Down (M.findWithDefault 0 (coerce r.moduleName) importers)
          pure (take (n + 1) (sortOn key found))
        else do
          found <- lookupItems conn qualifiedName output.library (n + 1)
          if null found then take (n + 1) . filter (endsWith qualifier) <$> lookupItems conn unqualified output.library 10000 else pure found
    others <- if null rows then take 8 . namesLike unqualified <$> declaredNames conn else pure []
    declarations <- for others \x -> (x,) . modulesOf qualifier <$> lookupItems conn x output.library 200
    pure (rows, [(x, ms) | (x, ms@(_ : _)) <- declarations])
  readSource <- sourceReader
  let (items, rest) = splitAt n rows
  sources <- for items readSource
  let encoded = encodeResults n (zip3 items (repeat []) sources <> [(item, [], Nothing) | item <- rest])
  hits <- if null rows && isNothing output.library then scan qualifiedName else pure []
  if output.json then BL.putStrLn (if null hits then encoded else encodeHits n hits) else if not (null hits) then do
    putStrLn "Source scan, not indexed:"
    for_ (take n hits) \h ->
      Prettyprinter.Render.Terminal.putDoc $
        pretty (Scan.qualifiedName h) <> line <> indent 2 (pretty h.file <> ":" <> pretty h.line) <> line <> sourceDoc h.source
          <> (if take 1 (T.words h.source.declaration) `elem` [["module"], ["record"], ["data"]] then indent 2 ("contents: outline" <+> pretty (Scan.qualifiedName h)) <> line else mempty)
    unless (null (drop n hits)) $ hPutStrLn stderr "More matches available"
  else do
    when (null items) $
      putStrLn $
        "No declaration is called " <> T.unpack qualifiedName <> "."
          <> (if null others then "" else " Similar names, with up to three of their modules:")
    for_ others \(x, ms) ->
      putStrLn . T.unpack $ "  " <> x <> "  -- " <> T.intercalate ", " (take 3 ms)
    for_ (zip items sources) \(item@LibraryItem {..}, source) ->
      Prettyprinter.Render.Terminal.putDoc $
        case source of
          Nothing -> pretty (qualified canonicalName) <+> colon <+> pretty (Unqualified originalSignature) <> line <> location item
          Just s -> pretty (qualified canonicalName) <> line <> location item <> sourceDoc s
    unless (null rest) $ hPutStrLn stderr "More matches available"

-- | All.tabulate also stands for Data.List.Relation.Unary.All.tabulate.
endsWith :: T.Text -> LibraryItem -> Bool
endsWith qualifier item = ("." <> qualifier) `T.isSuffixOf` coerce item.canonicalName.moduleName

-- | The modules of the declarations: first the given one, then those without
-- copies and with short names.
modulesOf :: T.Text -> [LibraryItem] -> [T.Text]
modulesOf preferred items =
  map (\(_, _, _, m) -> m) . sort . nubOrd $
    [(m /= preferred, isJust item.copyOf, T.count "." m, m) | item <- items, let m = coerce item.canonicalName.moduleName]

location :: LibraryItem -> Doc ann
location LibraryItem {..} = indent 2 (pretty canonicalName.libName <+> pretty moduleName <> "#" <> pretty position) <> line

sourceDoc :: Source -> Doc ann
sourceDoc Source {..} = indent 2 (vsep (pretty <$> modules <> T.lines declaration)) <> line

nameJSON :: QName -> JSON.Value
nameJSON name =
  JSON.object ["library" .= (coerce name.libName :: T.Text), "name" .= qualified name]

-- | The constants that the statement of a declaration mentions. Proofs are not
-- indexed, so these are not the dependencies of the proof.
dependencies :: Lookup -> IO ()
dependencies Lookup {..} = do
  n <- displayLimit output
  rows <- withConnect connSetting $ \conn -> lookupItems conn qualifiedName output.library (n + 1)
  let (items, rest) = splitAt n rows
      mentioned item = S.toList (constants item.originalSignature)
  if output.json
    then
      BL.putStrLn . JSON.encode $
        JSON.object
          [ "results"
              .= [ JSON.object
                     [ "library" .= (coerce item.canonicalName.libName :: T.Text),
                       "name" .= qualified item.canonicalName,
                       "dependencies" .= map nameJSON (mentioned item)
                     ]
                 | item <- items
                 ],
            "truncated" .= not (null rest)
          ]
    else do
      when (null items) $ hPutStrLn stderr "No matching declaration"
      for_ items \item -> do
        putStrLn (T.unpack (qualified item.canonicalName))
        for_ (mentioned item) \x -> putStrLn (T.unpack ("  " <> qualified x <> "  [" <> coerce x.libName <> "]"))

-- | The declarations whose statement mentions a constant.
uses :: Lookup -> IO ()
uses Lookup {..} = do
  n <- displayLimit output
  rows <- withConnect connSetting $ \conn -> statementUsers conn [qualifiedName] output.library (min n (maxBound - 1) + 1)
  let (users, rest) = splitAt n rows
  if output.json
    then BL.putStrLn . JSON.encode $ JSON.object ["results" .= map nameJSON users, "truncated" .= not (null rest)]
    else do
      when (null users) $ hPutStrLn stderr "No indexed declaration has this name, or no statement mentions it"
      for_ users \x -> putStrLn (T.unpack (qualified x <> "  [" <> coerce x.libName <> "]"))
      unless (null rest) $ hPutStrLn stderr "More matches available"

search :: Command -> IO ()
search Command {..} = do
  n <- displayLimit output
  withConnect connSetting \conn -> do
    runQuery (newDbReader conn) timeout query output n (\err -> putError err >> hPutStrLn stderr hint >> exitFailure)
  where
    hint = "\nTo search with operators and without implicit arguments, use: aegle find PATTERN"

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
          grouped = groupCopies (.item) ranked
      if output.json
        then BL.putStrLn (encodeResults n [(m.item, others, Nothing) | (m, others) <- grouped])
        else do
          let (shown, rest) = splitAt n grouped
          putResult r shown
          unless (null rest) $ hPutStrLn stderr "More matches available"

putResult :: Result -> [(Match, [QName])] -> IO ()
putResult Result {matches = _, ..} shown =
  Prettyprinter.Render.Terminal.putDoc (doc <> line)
  where
    numMatches = length shown

    doc =
      vsep
        [ numDoc,
          timeDoc,
          case shown of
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
        matchDoc <$> shown

    matchDoc (Match {item = LibraryItem {..}, ..}, others) =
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
                  _ -> Just $ "◦ re-exported as :" <+> names reexportedAs,
                case others of
                  [] -> Nothing
                  _ -> Just $ "◦ copies         :" <+> names others,
                case iso of
                  Refl -> Nothing
                  _ -> Just $ "◦ isomorphism    :" <+> pretty iso,
                case solution of
                  Opaque {} -> Nothing
                  _ -> Just $ "◦ solution       :" <+> pretty (Unqualified solution)
              ]
        ]

    names = hsep . punctuate comma . map \name -> pretty name.libName <+> pretty name.moduleName <> "." <> pretty name.name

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
  -- Not in the current directory: searches run from any checkout.
  logDir <- getXdgDirectory XdgState ("aegle" </> "search")
  let logFile = logDir </> "candidate-times.log"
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
