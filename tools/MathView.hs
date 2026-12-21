-- Generate an isolated Aegle input for agda-math. All paths refer to
-- libraries with a single src directory. No source library is edited.
import Control.Monad (forM_, unless, when)
import Data.Char (isSpace)
import Data.List (intercalate, sort)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Text.IO as T
import System.Directory
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath

files :: FilePath -> IO [FilePath]
files dir = do
  names <- sort <$> listDirectory dir
  fmap concat $ mapM visit names
  where
    visit name = do
      let p = dir </> name
      folder <- doesDirectoryExist p
      if folder then files p else pure [p | takeExtension p == ".agda"]

modules :: FilePath -> IO (M.Map String FilePath)
modules root = do
  let src = root </> "src"
  paths <- files src
  pure $ M.fromList [(intercalate "." (splitDirectories (dropExtension (makeRelative src p))), p) | p <- paths]

-- Use the longest module prefix so a different module A.B.C keeps its
-- own identity even when A.B is renamed. Preserve indentation and lines.
qualify :: S.Set String -> S.Set String -> String -> String
qualify known moved = go
  where
    go [] = []
    go ('-':'-':rest) = "--" ++ rest
    go ('"':rest) = '"' : quoted rest
    go (c:cs) | delim c = c : go cs
    go input = let (word, rest) = break delim input
                in prefix word ++ word ++ go rest
    quoted [] = []
    quoted ('\\':c:rest) = '\\' : c : quoted rest
    quoted ('"':rest) = '"' : go rest
    quoted (c:rest) = c : quoted rest
    delim c = isSpace c || c `elem` "(){};@\""
    prefix name
      | name `S.member` moved = "Math."
      | name `S.member` known = ""
      | otherwise = case break (== '.') (reverse name) of
          (_, '.':rest) -> prefix (reverse rest)
          _ -> ""

main :: IO ()
main = do
  args <- getArgs
  case args of
    math : out : roots@(_ : _) -> generate math out roots
    _ -> die "Usage: runghc tools/MathView.hs MATH OUTPUT OTHER_LIBRARIES..."

generate :: FilePath -> FilePath -> [FilePath] -> IO ()
generate math out roots = do
  root <- canonicalizePath math
  local <- modules root
  others <- S.unions <$> mapM (fmap M.keysSet . modules) roots
  let known = M.keysSet local <> others
      moved = S.intersection (M.keysSet local) others
      indexed m = if S.member m moved then "Math." ++ m else m
      relative m = (if S.member m moved then ("Math" </>) else id) $
        map (\c -> if c == '.' then pathSeparator else c) m <.> "agda"
  when (M.null local || any (\m -> S.member ("Math." ++ m) known) moved) $
    die "Empty library or conflicting Math namespace."
  let src = out </> "src"
  exists <- doesPathExist out
  when exists $ die ("Move the old generated view before regenerating: " ++ out)
  createDirectoryIfMissing True src
  copyFile (root </> "agda-math.agda-lib") (out </> "agda-math.agda-lib")
  forM_ (M.toList local) $ \(m, path) -> do
    let dest = src </> relative m
    createDirectoryIfMissing True (takeDirectory dest)
    body <- T.readFile path
    let result = T.unlines $ map (T.pack . qualify known moved . T.unpack) (T.lines body)
    unless (T.pack ("module " ++ indexed m) `T.isInfixOf` result) $
      die ("Check module header: " ++ path)
    T.writeFile dest result
  writeFile (out </> "sources.tsv") $ unlines [indexed m ++ "\t" ++ path | (m,path) <- M.toList local]
  putStrLn $ show (M.size local) ++ " modules, " ++ show (S.size moved) ++ " qualified"
