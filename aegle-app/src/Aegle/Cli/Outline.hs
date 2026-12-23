-- | List the declarations of a module as they are written. This reads the
-- source file only, so it also works for files that are not indexed yet.
module Aegle.Cli.Outline
  ( Command (..),
    outline,

    -- * Exported for tests
    Entry (..),
    declarations,
    select,
  )
where

import Aegle.Cli.Source
import Aegle.Prelude
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Data.Text.IO qualified as T
import System.Directory
import System.Exit
import System.FilePath
import System.IO

data Command = Command
  { target :: FilePath,
    words :: [T.Text]
  }

-- | A declaration, or the header of a module, record or data type.
data Entry = Entry
  { line :: Int,
    column :: Int,
    -- | Several for @x y : A@ and for the items of @open M public using (x; y)@.
    names :: [T.Text],
    header :: Bool,
    private :: Bool,
    text :: T.Text
  }
  deriving stock (Eq, Show)

outline :: Command -> IO ()
outline Command {..} = do
  isFile <- doesFileExist target
  roots <- concat . M.elems <$> libraryRoots
  let candidates = if isFile then [target] else [root </> T.unpack (T.replace "." "/" (T.pack target)) <.> "agda" | root <- roots]
  found <- filterM doesFileExist candidates
  case found of
    [] -> die $ "No file or module " <> target
    path : _ -> do
      contents <- readText path >>= maybe (die ("Cannot read " <> path)) pure
      hPutStrLn stderr path
      let entries = [e | e <- declarations contents, isFile || not e.private]
          shown = if null words then entries else map onlyMatching (select matches entries)
      for_ shown \e ->
        T.putStrLn $ T.justifyRight 5 ' ' (T.pack (show e.line)) <> "  " <> T.replicate e.column " " <> (if e.private then "private " else "") <> shorten e.text
      when (null shown) $ hPutStrLn stderr "No declaration matches"
  where
    matches = \x -> any (`T.isInfixOf` x) words
    shorten t = if T.length t > 400 then T.take 400 t <> " …" else t
    -- `open M public using (…) renaming (…)` can have a hundred items
    onlyMatching e = case publicItems e.text of
      [] -> e
      items ->
        let unlisted = T.unwords (takeWhile (`notElem` directives) (T.words e.text))
         in e {text = unlisted <> " (" <> T.intercalate "; " [item | (x, item) <- items, matches x] <> ")"}

-- | The matching declarations, each below the headers that enclose it. A header
-- is listed once.
select :: (T.Text -> Bool) -> [Entry] -> [Entry]
select matches = concat . snd . mapAccumL step []
  where
    -- the first argument: enclosing headers that are not listed yet, innermost first
    step headers e
      | any matches e.names = ([], reverse (e : enclosing))
      | otherwise = ([e | e.header] <> enclosing, [])
      where
        enclosing = dropWhile (\h -> h.column >= e.column) headers

-- | The declarations with a type signature, and the headers. Definitions,
-- local declarations and imports are left out.
declarations :: T.Text -> [Entry]
declarations = catMaybes . snd . mapAccumL entry [] . logicalLines
  where
    -- The enclosing blocks, innermost first, with their columns. A block
    -- contains the lines to the right of it.
    entry blocks (line, column, text) = case T.words text of
      [w] | w `elem` blockKeywords -> ((column, private || w == "private") : enclosing, Nothing)
      w : ws
        | w `elem` headerKeywords -> ((column, private) : enclosing, Just Entry {names = take 1 ws, header = True, ..})
        | w == "constructor" -> (enclosing, Just Entry {names = ws, header = False, ..})
        | w `elem` ["open", "import"], "public" `elem` ws -> (enclosing, Just Entry {names = map fst (publicItems text), header = False, ..})
        | w `notElem` notNames, (names, ":" : _) <- break (== ":") (w : ws), all isName names -> (enclosing, Just Entry {header = False, ..})
      _ -> (enclosing, Nothing)
      where
        enclosing = dropWhile (\(c, _) -> c >= column) blocks
        private = any snd enclosing
    notNames = ["open", "import", "infix", "infixl", "infixr", "syntax", "pattern", "variable", "unfolding"]
    isName x = x `notElem` ["=", "|", "..."] && not (T.any (`elem` ("(){}⦃⦄;" :: String)) x)

-- | The names that @open M public using (x) renaming (y to z)@ lists, here @x@
-- and @z@, each with the item as it is written. Empty for other declarations.
publicItems :: T.Text -> [(T.Text, T.Text)]
publicItems text
  | take 1 (T.words text) `elem` [["open"], ["import"]] =
      [ (snd (T.breakOnEnd " " item), item)
        | directive <- ["using", "renaming"],
          let (_, rest) = T.breakOn (" " <> directive) text,
          Just list <- [T.stripPrefix "(" (T.stripStart (T.drop (T.length directive + 1) rest))],
          item' <- T.splitOn ";" (T.takeWhile (/= ')') list),
          let item = T.unwords (T.words item'),
          not (T.null item)
      ]
  | otherwise = []

directives :: [T.Text]
directives = ["using", "renaming", "hiding"]

blockKeywords, headerKeywords :: [T.Text]
blockKeywords = ["private", "abstract", "instance", "mutual", "interleaved", "postulate", "field", "opaque", "macro"]
headerKeywords = ["module", "record", "data"]

-- | Each line that starts a declaration, joined with its continuation lines,
-- with its number and column. A keyword that opens a block gets its own line.
logicalLines :: T.Text -> [(Int, Int, T.Text)]
logicalLines = go . filter (not . T.null . T.strip . snd) . zip [1 ..] . map lineComment . T.lines . blockComments
  where
    go [] = []
    go ((n, l) : ls) = case T.words l of
      w : ws
        | w `elem` blockKeywords -> (n, column, w) : go ([(n, T.replicate (column + T.length w) " " <> T.drop (column + T.length w) l) | not (null ws)] <> ls)
        -- the lines after its `where` are the contents of a header
        | w `elem` headerKeywords ->
            let (start, rest) = break (("where" `elem`) . T.words . snd) ((n, l) : more)
             in joined (start <> take 1 rest) : go (drop 1 rest <> others)
      _ -> joined ((n, l) : more) : go others
      where
        column = indentation l
        (more, others) = span (\(_, x) -> indentation x > column) ls
        joined xs = (n, column, T.unwords (concatMap (T.words . snd) xs))

lineComment :: T.Text -> T.Text
lineComment l = case T.breakOn "--" l of
  (_, "") -> l
  (before, after)
    | T.null before || T.last before `elem` (" (){};" :: String) -> before
    | otherwise -> before <> "--" <> lineComment (T.drop 2 after)

-- | Remove block comments and pragmas, but keep the line breaks.
blockComments :: T.Text -> T.Text
blockComments = T.concat . outside
  where
    outside t = case T.breakOn "{-" t of
      (_, "") -> [t]
      (before, rest) -> before : inside (1 :: Int) (T.drop 2 rest)
    inside depth t
      | depth == 0 = outside t
      | T.null t = []
      | otherwise =
          let (before, rest) = T.breakOn "-}" t
              opened = T.count "{-" before
           in T.filter (== '\n') before : inside (depth + opened - 1) (T.drop 2 rest)
