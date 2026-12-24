-- | The declarations of a source file, read without Agda.
module Aegle.Cli.Outline.Parser
  ( Entry (..),
    declarations,
    select,
    withHeaders,
    publicItems,
    directives,
  )
where

import Aegle.Cli.Source
import Aegle.Prelude
import Data.Text qualified as T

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

-- | Each entry with the headers that enclose it, outermost first.
withHeaders :: [Entry] -> [([Entry], Entry)]
withHeaders = snd . mapAccumL step []
  where
    step headers e =
      let enclosing = dropWhile (\h -> h.column >= e.column) headers
       in ([e | e.header] <> enclosing, (reverse enclosing, e))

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
