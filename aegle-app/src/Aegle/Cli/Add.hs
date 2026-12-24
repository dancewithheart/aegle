-- | Add single files to an index, for example as soon as Agda has checked them.
module Aegle.Cli.Add
  ( Command (..),
    add,
    addInto,

    -- * Exported for tests
    LibraryFile (..),
    dependenciesOf,
  )
where

import Aegle.Cli.Index (indexSettings, legacySettings, newStore)
import Aegle.Cli.Search (withConnect)
import Aegle.Cli.Source
import Aegle.Database.Backend.PostgreSQL
import Aegle.Index qualified as Index
import Aegle.Prelude
import Data.IORef
import Data.List qualified as L
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Hasql.Connection (Connection)
import Hasql.Connection.Setting (Setting)
import Numeric (showFFloat)
import System.Directory
import System.Environment
import System.Exit
import System.FilePath
import System.IO
import System.IO.Temp (withSystemTempDirectory)

data Command = Command
  { connSetting :: Setting,
    files :: [FilePath]
  }

data LibraryFile = LibraryFile
  { path :: FilePath,
    name :: T.Text,
    depends :: [T.Text]
  }
  deriving stock (Eq, Show)

-- | The library of the files replaces the registered one of the same name, so
-- that a checkout of a library can add to the index of another copy of it.
add :: Command -> IO ()
add Command {..} = do
  hSetBuffering stdout LineBuffering
  paths <- for files \file -> do
    exists <- doesFileExist file
    unless exists $ die ("No file " <> file)
    makeAbsolute file
  roots <- nubOrd <$> traverse (libraryOf . takeDirectory) paths
  own <- case roots of
    [root] -> readLibrary root >>= maybe (die ("Cannot read " <> root)) pure
    _ -> die "Expected files of one library"
  registered <- catMaybes <$> (traverse readLibrary =<< registeredLibraries)
  let libraries = dependenciesOf own registered
  includes <- libraryIncludes own.path
  modules <- for paths \path -> case [m | dir <- includes, Just m <- [L.stripPrefix (addTrailingPathSeparator dir) path]] of
    m : _ -> pure (T.replace "/" "." (T.pack (dropExtension m)))
    [] -> die (path <> " is not in an include directory of " <> own.path)
  withSystemTempDirectory "aegle-add" \dir -> do
    T.writeFile (dir </> "libraries") (T.unlines [T.pack l.path | l <- libraries])
    setEnv "AGDA_DIR" dir
    failed <- withConnect connSetting \conn -> addInto conn [takeDirectory l.path | l <- libraries] modules
    when failed exitFailure

-- | Add modules of the libraries in the given directories. True if some of
-- them could not be added.
addInto :: Connection -> [FilePath] -> [T.Text] -> IO Bool
addInto conn directories modules = do
  failed <- newIORef False
  -- before Agda loads anything, so that waiting processes stay small
  lockForIndexing conn
  fillConstants conn
  checked <-
    Index.validate
      Index.Config
        { libraryConfigs = [Index.LibraryConfig {path, transparentDefPolicy = Index.AllExcept mempty} | path <- directories],
          definitionTimeout = Just 10,
          moduleTimeout = Just 600,
          interfaceOnly = True,
          indexedModules = mempty
        }
      (\_ _ -> pure ())
  indexed <- prepareBuild conn (ResumeAccepting legacySettings) indexSettings
  let reporter event = case event.step of
        Index.ModuleFinished _ _ file secs | event.phase == Index.Translate -> putStrLn ("Added " <> file <> "  " <> showFFloat (Just 1) secs " s")
        Index.ModuleCached _ _ file | event.phase == Index.Translate -> putStrLn ("Already indexed " <> file)
        Index.ModuleIncomplete _ _ file problem -> do
          writeIORef failed True
          putStrLn ("Not added " <> file <> ": " <> T.unpack problem.detail <> (if problem.kind == Index.NoInterface then ". Check the file with Agda first." else ""))
        _ -> pure ()
  Index.runSelected checked (newStore conn) indexed reporter (newModuleBuilder conn) modules
  readIORef failed

-- | A library and the registered ones that it needs.
dependenciesOf :: LibraryFile -> [LibraryFile] -> [LibraryFile]
dependenciesOf own registered = own : filter ((`elem` needed) . (.name)) others
  where
    others = [l | l <- registered, l.name /= own.name]
    needed = go [] own.depends
    go seen = \case
      [] -> seen
      d : ds
        | d `elem` seen -> go seen ds
        | otherwise -> go (d : seen) (concat [l.depends | l <- others, l.name == d] <> ds)

readLibrary :: FilePath -> IO (Maybe LibraryFile)
readLibrary path = readText path <&> \contents -> do
  fields <- libraryFields <$> contents
  name <- M.lookup "name" fields
  pure LibraryFile {depends = foldMap (T.words . T.replace "," " ") (M.lookup "depend" fields), ..}

libraryIncludes :: FilePath -> IO [FilePath]
libraryIncludes path = do
  fields <- maybe mempty libraryFields <$> readText path
  pure [normalise (takeDirectory path </> T.unpack d) | d <- maybe ["."] T.words (M.lookup "include" fields)]

-- | The @.agda-lib@ file in the nearest enclosing directory.
libraryOf :: FilePath -> IO FilePath
libraryOf dir = do
  entries <- listDirectory dir
  case [dir </> e | e <- entries, takeExtension e == ".agda-lib"] of
    file : _ -> pure file
    [] | takeDirectory dir == dir -> die "The file does not belong to a library"
       | otherwise -> libraryOf (takeDirectory dir)
