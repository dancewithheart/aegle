-- | Validate the configured libraries before indexing.
module Aegle.Index.Dependencies
  ( MissingDependency (..),
    MissingDependencies (..),
    missingDependencies,
    DependencyMismatch (..),
    dependencyMismatches,
    readLibraryFiles,
    DuplicateModules (..),
    duplicateModules,
    libraryModules,
    libraryFiles,
  )
where

import Aegle.Prelude
import Agda.Compiler.Backend (runTCMTop')
import Agda.Interaction.Library
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.TypeChecking.Monad.Options (libToTCM)
import Agda.Interaction.FindFile (hasAgdaExtension)
import Data.List (intercalate)
import Data.Map.Strict qualified as M
import System.Directory (canonicalizePath, doesDirectoryExist, listDirectory)
import System.FilePath

-- | Library @dependent@ declares @depend: dependency@, but no configured
-- library matches @dependency@.
data MissingDependency = MissingDependency
  { dependent :: LibName,
    dependency :: LibName
  }
  deriving stock (Eq, Show)

newtype MissingDependencies = MissingDependencies [MissingDependency]
  deriving stock (Show)

instance Exception MissingDependencies where
  displayException (MissingDependencies missing) =
    unlines $
      "Configured libraries depend on libraries that are not configured:"
        : [ "  " <> prettyShow m.dependent <> " depends on " <> prettyShow m.dependency
          | m <- missing
          ]
        ++ [ "Every dependency must be indexed. Add these libraries to the configuration file.",
             "Agda resolves `depend:` entries through the libraries file (see AGDA_DIR)."
           ]

-- | Dependencies not provided by any of the given libraries. Names match as in
-- Agda's library resolution ('findLib''): an unversioned dependency matches
-- every version.
missingDependencies :: [AgdaLibFile] -> [MissingDependency]
missingDependencies libs =
  [ MissingDependency lib._libName dep
  | lib <- libs,
    dep <- lib._libDepends,
    null (findLib' (._libName) dep libs)
  ]

-- | Agda resolves @dependency@ of @dependent@ to @resolved@, but the
-- configuration indexes a library of that name at @configured@.
data DependencyMismatch = DependencyMismatch
  { dependent :: LibName,
    dependency :: LibName,
    resolved :: FilePath,
    configured :: FilePath
  }
  deriving stock (Eq, Show)

-- | Compare the libraries Agda would load for each dependency (the installed
-- libraries) with the configured ones, by @.agda-lib@ file location.
dependencyMismatches ::
  -- | Configured libraries.
  [AgdaLibFile] ->
  -- | Installed libraries.
  [AgdaLibFile] ->
  [DependencyMismatch]
dependencyMismatches configured installed =
  [ DependencyMismatch lib._libName dep (dir r) (dir c)
  | lib <- configured,
    dep <- lib._libDepends,
    r : _ <- [findLib' (._libName) dep installed],
    c : _ <- [findLib' (._libName) dep configured],
    dir r /= dir c
  ]
  where
    dir l = takeDirectory l._libFile

-- | Read the @.agda-lib@ file of each library directory and, if any of them
-- has dependencies, the installed libraries from the libraries file. Library
-- file paths are canonicalised.
readLibraryFiles :: [FilePath] -> IO ([AgdaLibFile], [AgdaLibFile])
readLibraryFiles paths = do
  (configured, installed) <- runTCMTop' $ libToTCM do
    configured <- for paths \path ->
      getAgdaLibFile path >>= \case
        [file] -> pure file
        _ -> error $ "Expected exactly one .agda-lib file in " <> path
    installed <-
      if any (not . null . (._libDepends)) configured
        then getInstalledLibraries Nothing
        else pure []
    pure (configured, installed)
  let canonical l = (\f -> l {_libFile = f}) <$> canonicalizePath l._libFile
  liftA2 (,) (traverse canonical configured) (traverse canonical installed)

-- | Top-level modules defined by more than one configured library. Agda
-- derives the identity of a name from its top-level module name, so such
-- libraries cannot be indexed together.
newtype DuplicateModules = DuplicateModules [(String, [LibName])]
  deriving stock (Show)

instance Exception DuplicateModules where
  displayException (DuplicateModules dups) =
    unlines $
      "Several configured libraries define the same modules:"
        : [ "  " <> m <> " in " <> intercalate ", " (map prettyShow libs)
          | (m, libs) <- dups
          ]
        ++ ["Index these libraries in separate databases."]

duplicateModules :: [(LibName, [String])] -> [(String, [LibName])]
duplicateModules libs =
  M.toList $
    M.filter ((> 1) . length) $
      M.fromListWith (flip (++)) [(m, [l]) | (l, ms) <- libs, m <- ms]

-- | Module names of the source files under the include directories.
libraryModules :: AgdaLibFile -> IO [String]
libraryModules lib = map fst <$> libraryFiles lib

-- | Module names and paths of the source files under the include directories.
libraryFiles :: AgdaLibFile -> IO [(String, FilePath)]
libraryFiles lib =
  concat <$> for lib._libIncludes \inc -> do
    let root = normalise (takeDirectory lib._libFile </> inc)
    files <- sourceFiles root
    pure [(intercalate "." (splitDirectories (dropExtensions (makeRelative root f))), f) | f <- files]
  where
    sourceFiles dir =
      doesDirectoryExist dir >>= \case
        False -> pure []
        True -> do
          entries <- map (dir </>) <$> listDirectory dir
          concat <$> for entries \e ->
            doesDirectoryExist e >>= \case
              True -> sourceFiles e
              False -> pure [e | hasAgdaExtension e]
