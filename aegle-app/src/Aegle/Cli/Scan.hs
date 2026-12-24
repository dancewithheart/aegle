-- | Find declarations in source files that are newer than the index.
module Aegle.Cli.Scan
  ( Hit (..),
    qualifiedName,
    scan,
    moduleFiles,
    modulesContaining,
    agdaFiles,

    -- * Exported for tests
    hitsIn,
  )
where

import Aegle.Cli.Names
import Aegle.Cli.Outline.Parser
import Aegle.Cli.Source
import Aegle.Prelude
import Control.Exception (IOException, try)
import Data.ByteString qualified as BS
import Data.Text qualified as T
import Data.Text.Encoding qualified as T
import System.Directory
import System.FilePath

-- | A public declaration, found by reading a source file.
data Hit = Hit
  { file :: FilePath,
    line :: Int,
    -- | The module with its own file.
    topLevel :: T.Text,
    -- | The path of the enclosing module or record inside it.
    inner :: T.Text,
    name :: T.Text,
    -- | The headers with parameters around the declaration, and its text.
    source :: Source
  }
  deriving stock (Eq, Show)

qualifiedName :: Hit -> T.Text
qualifiedName h = T.intercalate "." (filter (not . T.null) [h.topLevel, h.inner, h.name])

-- | The files of a module below the given directories.
moduleFiles :: [FilePath] -> T.Text -> IO [FilePath]
moduleFiles roots m = filterM doesFileExist [root </> T.unpack (T.replace "." "/" m) <.> "agda" | root <- roots]

-- | The modules whose name contains a text, with their files. If the text is
-- the end of a module name, such as @JetCokernel@ or @Algebra.JetCokernel@,
-- only these modules are returned. Otherwise case is ignored. Of a module that
-- occurs in several directories the first file is returned.
modulesContaining :: [FilePath] -> T.Text -> IO [(T.Text, FilePath)]
modulesContaining roots part = do
  files <- concat <$> for roots \root -> map (\path -> (moduleName path, root </> path)) <$> agdaFiles root
  let modules = nubOrdOn fst files
      ends = filter ((("." <> part) `T.isSuffixOf`) . ("." <>) . fst) modules
      inside = filter ((T.toLower part `T.isInfixOf`) . T.toLower . fst) modules
  pure if null ends then inside else ends
  where
    moduleName = T.replace "/" "." . T.pack . dropExtension

-- | The declarations with a name, qualified by all, some or none of its
-- modules. Of a module that occurs in several directories the first is read.
scan :: T.Text -> IO [Hit]
scan query = do
  roots <- sourceRoots
  files <- concat <$> for roots \root -> map (root,) <$> agdaFiles root
  concat <$> for (nubOrdOn snd files) \(root, path) -> do
    bytes <- either (\(_ :: IOException) -> "") id <$> try (BS.readFile (root </> path))
    pure
      if needle `BS.isInfixOf` bytes
        then foldMap (hitsIn (root </> path) (T.replace "/" "." (T.pack (dropExtension path))) query) (either (const Nothing) Just (T.decodeUtf8' bytes))
        else []
  where
    needle = T.encodeUtf8 (T.dropAround (== '_') (snd (splitName query)))

hitsIn :: FilePath -> T.Text -> T.Text -> T.Text -> [Hit]
hitsIn file topLevel query contents =
  [ hit
  | (headers, e) <- withHeaders entries,
    not e.private,
    name <- e.names,
    bare name == bare x,
    e.names /= [topLevel],
    let hit =
          Hit
            { line = e.line,
              inner = T.intercalate "." (concatMap (.names) headers),
              source = Source {modules = [h.text | h <- top <> headers, T.any (`elem` ("({⦃" :: String)) h.text], declaration = e.text},
              ..
            },
    T.null qualifier || ("." <> qualifier) `T.isSuffixOf` ("." <> T.intercalate "." (filter (not . T.null) [topLevel, hit.inner]))
  ]
  where
    (qualifier, x) = splitName query
    entries = declarations contents
    top = take 1 [e | e <- entries, e.header, e.names == [topLevel]]
    bare = T.dropAround (== '_')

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
