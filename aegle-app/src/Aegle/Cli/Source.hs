-- | Show declarations as they are written in the source files, with their
-- implicit arguments and the parameters of the enclosing modules. The index
-- stores neither.
module Aegle.Cli.Source
  ( Source (..),
    SourceReader,
    sourceReader,
    declarationAt,
    libraryRoots,
    libraryFields,
    registeredLibraries,
    sourceRoots,
    readText,
    indentation,
  )
where

import Aegle.Core.Name
import Aegle.Database.Backend
import Aegle.Prelude
import Control.Exception (IOException, try)
import Data.ByteString qualified as BS
import Data.IORef
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Data.Text.Encoding qualified as T
import System.Directory
import System.Environment
import System.FilePath

data Source = Source
  { -- | The headers of the enclosing modules, outermost first.
    modules :: [T.Text],
    -- | The type signature or the head of the declaration.
    declaration :: T.Text
  }
  deriving stock (Eq, Show)

type SourceReader = LibraryItem -> IO (Maybe Source)

-- | Find sources through the @libraries@ file of @AGDA_DIR@. The result is
-- 'Nothing' if the file is missing or has changed since it was indexed.
sourceReader :: IO SourceReader
sourceReader = do
  roots <- libraryRoots
  current <- sourceRoots
  cache <- newIORef M.empty
  pure \item -> do
    let QName {libName, name} = item.canonicalName
        file = T.unpack (T.replace "." "/" (coerce item.moduleName)) <.> "agda"
        -- A copy made by a module application points to a module that may belong
        -- to another library.
        own = M.findWithDefault [] (coerce libName) roots
    -- A module added since then is only in the current sources.
    flip firstJustM (own <> concat (M.elems roots) <> current) \root -> do
      let path = root </> file
      contents <-
        M.lookup path <$> readIORef cache >>= \case
          Just text -> pure text
          Nothing -> do
            text <- readText path
            text <$ modifyIORef' cache (M.insert path text)
      pure $ declarationAt (coerce item.moduleName) (coerce name) item.position =<< contents
  where
    firstJustM f = \case
      [] -> pure Nothing
      x : xs -> f x >>= maybe (firstJustM f xs) (pure . Just)

readText :: FilePath -> IO (Maybe T.Text)
readText path =
  try @IOException (BS.readFile path) <&> \case
    Left _ -> Nothing
    Right bytes -> either (const Nothing) Just (T.decodeUtf8' bytes)

-- | The number of leading spaces.
indentation :: T.Text -> Int
indentation = T.length . T.takeWhile (== ' ')

-- | The directories in @AEGLE_SOURCES@, separated by colons, best first.
sourceRoots :: IO [FilePath]
sourceRoots = maybe [] splitSearchPath <$> lookupEnv "AEGLE_SOURCES"

-- | The @.agda-lib@ files that the @libraries@ file of @AGDA_DIR@ lists.
registeredLibraries :: IO [FilePath]
registeredLibraries = do
  dir <- maybe ((</> ".agda") <$> getHomeDirectory) pure =<< lookupEnv "AGDA_DIR"
  filter (not . null) . maybe [] (map (T.unpack . T.strip) . T.lines) <$> readText (dir </> "libraries")

-- | The include directories of each registered library.
libraryRoots :: IO (M.Map T.Text [FilePath])
libraryRoots = do
  files <- registeredLibraries
  M.fromList . catMaybes <$> for files \file -> do
    readText file <&> \contents -> do
      let fields = libraryFields (fold contents)
      name <- M.lookup "name" fields
      pure (name, [takeDirectory file </> T.unpack d | d <- maybe ["."] T.words (M.lookup "include" fields)])

-- | The fields of an @.agda-lib@ file. A field continues on indented lines.
libraryFields :: T.Text -> M.Map T.Text T.Text
libraryFields = M.fromListWith (\new old -> old <> " " <> new) . go "" . T.lines
  where
    go field = \case
      [] -> []
      l : ls
        | T.null text || "--" `T.isPrefixOf` text -> go field ls
        | T.take 1 l == " " -> (field, text) : go field ls
        | otherwise ->
            let (key, value) = T.breakOn ":" text
             in (key, T.strip (T.drop 1 value)) : go key ls
        where
          text = T.strip l

-- | The declaration at a position (counted from 1) of a module.
declarationAt :: T.Text -> T.Text -> Int -> T.Text -> Maybe Source
declarationAt topLevel name position contents = do
  let (before, after) = T.splitAt (position - 1) contents
      lineStart = T.takeWhileEnd (/= '\n') before
      above = T.lines (T.dropEnd (T.length lineStart) before)
      (firstLine, below) = case T.lines (lineStart <> after) of
        l : ls -> (l, ls)
        [] -> ("", [])
      column = indent firstLine
  guard $ name `T.isPrefixOf` after
  let continuation = takeWhile (\l -> indent l > column && not (T.null (T.strip l))) below
      enclosing = headers column (reverse above)
  pure
    Source
      { modules = [h | h <- topHeader (T.lines contents), h `notElem` enclosing] <> reverse enclosing,
        declaration = dedent column (firstLine : take 40 continuation)
      }
  where
    indent = indentation
    dedent n = T.intercalate "\n" . map (T.stripEnd . T.drop n)

    -- the module headers above, each less indented than the one before
    headers column = go []
      where
        go _ [] = []
        go _ _ | column == 0 = []
        go later (l : ls)
          | T.null (T.strip l) || indent l >= column = go (l : later) ls
          | isHeader l = header (l : later) : headers (indent l) ls
          | otherwise = go (l : later) ls

    -- the parameters of the top-level module
    topHeader ls = case dropWhile (not . isTop) ls of
      [] -> []
      rest -> [h | let h = header rest, T.any (`elem` ("({⦃" :: String)) h]
    isTop l = case T.words l of
      "module" : m : _ -> m == topLevel
      _ -> False
    isHeader l = take 1 (T.words l) == ["module"] && T.words l !! 1 /= topLevel

    -- a header extends to its `where`
    header ls =
      let (start, rest) = break (elem "where" . T.words) (take 40 ls)
       in T.unwords (T.words (T.unwords (start <> take 1 rest)))
