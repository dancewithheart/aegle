-- | Suggest the import for a name that is not in scope.
--
-- The index knows which modules export a name. Which of them to import is a
-- convention, so the modules are ranked by how our libraries import the name.
module Aegle.Cli.Import
  ( Command (..),
    importNames,

    -- * Exported for tests
    Import (..),
    importsOf,
    Missing (..),
    missingNames,
    Exported (..),
    Suggestion (..),
    suggest,
    similarNames,
  )
where

import Aegle.Cli.Search (withConnect)
import Aegle.Cli.Source
import Aegle.Core.Name
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude
import Control.Exception (IOException, try)
import Data.Char (isAlphaNum, isLetter)
import Data.List qualified as L
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Hasql.Connection (Connection)
import Hasql.Connection.Setting (Setting)
import System.Directory
import System.FilePath

data Command = Command
  { connSetting :: Setting,
    -- | Read Agda's messages from the standard input if there are none.
    names :: [T.Text],
    file :: Maybe FilePath
  }

--------------------------------------------------------------------------------
-- Import statements

data Import = Import
  { line :: Int,
    opened :: Bool,
    imported :: T.Text,
    alias :: Maybe T.Text,
    -- | 'Nothing' without a @using@ directive.
    using :: Maybe [T.Text],
    renaming :: [T.Text]
  }
  deriving stock (Eq, Show)

importsOf :: T.Text -> [Import]
importsOf = go . zip [1 ..] . T.lines
  where
    go = \case
      [] -> []
      (n, l) : ls
        | isImport (T.stripStart l) -> statement n l ls
        | otherwise -> go ls
    isImport l = "import " `T.isPrefixOf` l || maybe False (("import " `T.isPrefixOf`) . T.stripStart) (T.stripPrefix "open " l)
    statement n l ls =
      let (more, rest) = span (\(_, x) -> T.null (T.strip x) || indentation x > indentation l) ls
          ts = concatMap tokens (l : map snd more)
       in case dropWhile (/= "import") ts of
            _ : m : directives -> directive directives (Import n (take 1 ts == ["open"]) m Nothing Nothing []) : go rest
            _ -> go rest
    directive = \case
      "as" : a : ts -> \i -> directive ts i {alias = Just a}
      "using" : "(" : ts -> \i -> let (xs, rest) = items ts in directive rest i {using = Just xs}
      "renaming" : "(" : ts -> \i -> let (xs, rest) = items ts in directive rest i {renaming = xs}
      "hiding" : "(" : ts -> directive (snd (items ts))
      _ : ts -> directive ts
      [] -> id
    -- the items up to the closing parenthesis; of @x to y@ keep @x@
    items ts =
      let (inside, rest) = break (== ")") ts
       in ([x | x : _ <- dropWhile (== "module") <$> splitOn ";" inside], drop 1 rest)
    splitOn sep xs = case break (== sep) xs of
      (a, _ : b) -> a : splitOn sep b
      (a, []) -> [a]
    tokens = L.takeWhile (not . ("--" `T.isPrefixOf`)) . T.words . T.concatMap (\c -> if c `elem` ("();" :: String) then T.pack [' ', c, ' '] else T.singleton c)

--------------------------------------------------------------------------------
-- Agda's messages

-- | A name that Agda could not resolve, with its place.
data Missing = Missing
  { name :: T.Text,
    place :: Maybe (FilePath, Int)
  }
  deriving stock (Eq, Ord, Show)

missingNames :: T.Text -> [Missing]
missingNames = nubOrd . go . map T.strip . T.lines
  where
    go = \case
      l : x : at : ls | "Not in scope:" `T.isSuffixOf` l, Just p <- position at -> Missing x (Just p) : go ls
      _ : ls -> go ls
      [] -> []
    -- at FILE:LINE.COLUMN
    position l = do
      (path, pos) <- T.breakOnEnd ":" <$> T.stripPrefix "at " l
      n <- readMaybe (T.unpack (T.takeWhile (/= '.') pos))
      pure (T.unpack (T.dropEnd 1 path), n)

--------------------------------------------------------------------------------
-- Ranking

-- | A name, the module that exports it, and the definition it stands for.
data Exported = Exported
  { name :: T.Text,
    path :: T.Text,
    definition :: QName
  }

data Suggestion = Suggestion
  { name :: T.Text,
    -- | A module with its own file.
    file :: T.Text,
    -- | The path of a module inside it.
    inner :: T.Text,
    -- | The number of files that import the name from the module.
    count :: Int
  }
  deriving stock (Eq, Show)

-- | The best modules to import a name from, best first.
suggest ::
  -- | all modules with their own file
  S.Set T.Text ->
  -- | how often a name is imported from a module
  M.Map (T.Text, T.Text) Int ->
  -- | the imports of the file in question
  [Import] ->
  [Exported] ->
  T.Text ->
  [Suggestion]
suggest files counts imports exported x =
  sortOn key . filter plausible . nubOrdOn (\s -> (s.name, s.file, s.inner)) $
    [ Suggestion {name = e.name, count = M.findWithDefault 0 (e.name, e.path) counts, ..}
    | e <- candidates,
      Just (file, inner) <- [importable e.path],
      -- a constructor or a field is also exported by the module around its type
      T.null inner || (e.name, e.definition) `S.notMember` outermost
    ]
  where
    -- Agda reports the first part of an operator that it does not know: for
    -- `,` prefer `_,_` to `[_,_]`.
    candidates = if null leading then partial else leading
    leading = [e | e <- exported, sameName e.name || take 1 (parts e.name) == [x]]
    partial = [e | e <- exported, x `elem` parts e.name]
    sameName n = T.dropAround (== '_') n == T.dropAround (== '_') x
    parts = filter (not . T.null) . T.splitOn "_"
    outermost = S.fromList [(e.name, e.definition) | e <- candidates, e.path `S.member` files]
    opened = S.fromList [i.imported | i <- imports, i.opened]
    key s = (not (T.null s.inner), Down s.count, s.file `S.notMember` opened, "Example" `T.isInfixOf` s.file, T.count "." s.file, T.length s.file, s.file, s.name)
    -- a short word that few files import is a local variable
    plausible s = s.count >= 10 || T.length x > 2 || T.any (not . isAlphaNum) x
    importable path =
      listToMaybe
        [ (file, T.drop 1 (T.drop (T.length file) path))
        | prefix <- L.tails (reverse (T.splitOn "." path)),
          not (null prefix),
          let file = T.intercalate "." (reverse prefix),
          file `S.member` files
        ]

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

--------------------------------------------------------------------------------
-- Reading the libraries

data LibrarySources = LibrarySources
  { -- | All modules with their own file.
    modules :: S.Set T.Text,
    -- | The import statements of our own files.
    imported :: [(FilePath, [Import])]
  }

-- | The standard library is left out of the statistics: it avoids its own
-- convenience modules.
librarySources :: IO LibrarySources
librarySources = do
  roots <- M.toList <$> libraryRoots
  files <- concat <$> for [(name, root) | (name, dirs) <- roots, root <- dirs] \(name, root) ->
    map (\path -> (name, root </> path, path)) <$> agdaFiles root
  let ours = [(full, path) | (name, full, path) <- files, not ("standard-library" `T.isPrefixOf` name)]
  imported <- for ours \(full, path) -> (path,) . foldMap importsOf <$> readText full
  pure LibrarySources {modules = S.fromList [T.replace "/" "." (T.pack (dropExtension path)) | (_, _, path) <- files], ..}

-- | The Agda files below a directory, relative to it.
agdaFiles :: FilePath -> IO [FilePath]
agdaFiles root = go ""
  where
    go dir = do
      entries <- either (\(_ :: IOException) -> []) id <$> try (listDirectory (root </> dir))
      concat <$> for [dir </> e | e <- entries, take 1 e `notElem` [".", "#", "_"]] entry
    entry path
      | takeExtension path == ".agda" = pure [path]
      | hasExtension path = pure []
      | otherwise = go path

--------------------------------------------------------------------------------

importNames :: Command -> IO ()
importNames Command {..} = do
  missing <- if null names then missingNames <$> T.getContents else pure [Missing x ((,0) <$> file) | x <- names]
  unless (null missing) do
    sources <- librarySources
    readSource <- sourceReader
    withConnect connSetting \conn -> do
      let parts = nubOrd [p | m <- missing, p <- T.splitOn "_" (snd (splitName m.name)), not (T.null p)]
      exported <- map (\(n, p, q) -> Exported n p q) <$> namesWithParts conn parts
      for_ missing (report conn sources readSource exported)

report :: Connection -> LibrarySources -> SourceReader -> [Exported] -> Missing -> IO ()
report conn LibrarySources {..} readSource exported missing = do
  imports <- maybe (pure []) (fmap (foldMap importsOf) . readText . fst) missing.place
  let others = [i | (path, is) <- imported, maybe True (not . (path `L.isSuffixOf`) . fst) missing.place, i <- is]
      counts = M.fromListWith (+) [((x, i.imported), 1) | i <- others, x <- fold i.using <> i.renaming]
      (qualifier, x) = splitName missing.name
      -- the module that a qualifier stands for, here or usually
      qualified
        | T.null qualifier = Nothing
        | otherwise =
            listToMaybe $
              [i.imported | i <- imports, i.alias == Just qualifier || i.imported == qualifier]
                <> [m | qualifier `S.member` modules, m <- [qualifier]]
      usual = map snd . sortOn (\(n, m) -> (Down n, m)) . map swap' . M.toList $ M.fromListWith (+) [(i.imported, 1 :: Int) | i <- others, i.alias == Just qualifier]
      swap' (a, b) = (b, a)
  let found = suggest modules counts imports exported x
      family m = T.intercalate "." (take 2 (T.splitOn "." m))
      parent = T.intercalate "." . L.init . T.splitOn "."
      relevant = case qualified of
        Just m -> [s | s <- found, s.file /= m, family s.file == family m, s.count > 0 || parent s.file == parent m]
        Nothing -> found
      missingAlias = if isNothing qualified then [m | m <- take 6 usual, s <- found, s.file == m, T.null s.inner] else []
  near <- case qualified of
    Just m | null relevant || maybe True ((== 0) . (.count)) (listToMaybe relevant) -> map (m,) . take 3 . similarNames 0.6 x <$> moduleExports conn m
    Nothing
      | null relevant, T.length x >= 5 -> do
          available <- for (nubOrd [i.imported | i <- imports]) \m -> map (m,) <$> moduleExports conn m
          let table = M.fromList [(y, m) | (m, y) <- concat available]
          pure [(m, y) | y <- take 3 (similarNames 0.75 x (M.keys table)), Just m <- [M.lookup y table]]
    _ -> pure []
  unless (null relevant && null near && null missingAlias) do
    T.putStrLn $ missing.name <> fold ["  (line " <> T.pack (show n) <> ")" | Just (_, n) <- [missing.place], n > 0]
    for_ qualified \m -> T.putStrLn ("  not in " <> m)
    case missingAlias of
      m : _ -> T.putStrLn ("  import " <> m <> " as " <> qualifier) *> signature m x
      [] -> for_ (listToMaybe relevant) \s -> do
        T.putStrLn ("  " <> statement imports s)
        signature (T.intercalate "." (s.file : [s.inner | not (T.null s.inner)])) s.name
        let rest = take 3 [r | r <- drop 1 relevant, r.count > 0 || s.count == 0]
        unless (null rest) $ T.putStrLn ("  or from " <> T.intercalate ", " [r.file <> foldMap ("." <>) [r.inner | not (T.null r.inner)] <> files r.count | r <- rest])
    unless (null near) do
      T.putStrLn "  similar names:"
      for_ near \(m, y) -> signature m y
  where
    statement imports s
      | not (T.null s.inner) = "in module " <> s.inner <> " of " <> s.file <> files s.count
      | Just i <- L.find (\i -> i.imported == s.file && i.opened && isJust i.using) imports =
          "add " <> s.name <> " to the import of " <> s.file <> " in line " <> T.pack (show i.line)
      | otherwise = "open import " <> s.file <> " using (" <> s.name <> ")" <> files s.count
    files n = if n == 0 then "" else "  -- " <> T.pack (show n) <> (if n == 1 then " file" else " files")
    signature m y = do
      items <- lookupItems conn (m <> "." <> y) Nothing 1
      for_ items \item ->
        readSource item >>= traverse_ \s ->
          T.putStrLn ("    " <> T.take 240 (T.unwords (T.words s.declaration)))

-- | @Q.*-comm@ is @*-comm@ qualified by @Q@.
splitName :: T.Text -> (T.Text, T.Text)
splitName w = case T.splitOn "." w of
  parts | length parts > 1, not (any T.null parts) -> (T.intercalate "." (L.init parts), L.last parts)
  _ -> ("", w)
