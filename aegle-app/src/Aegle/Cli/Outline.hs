-- | List the declarations of a module as they are written. This reads the
-- source file only, so it also works for files that are not indexed yet.
module Aegle.Cli.Outline
  ( Command (..),
    outline,
  )
where

import Aegle.Cli.Outline.Parser
import Aegle.Cli.Scan
import Aegle.Cli.Source
import Aegle.Prelude
import Data.List qualified as L
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Data.Text.IO qualified as T
import System.Directory
import System.Exit
import System.IO

data Command = Command
  { target :: FilePath,
    words :: [T.Text]
  }

outline :: Command -> IO ()
outline Command {..} = do
  isFile <- doesFileExist target
  roots <- concat . M.elems <$> libraryRoots
  sources <- sourceRoots
  -- The current sources come first: the indexed copy can be older. The last
  -- parts of the name can be modules inside the file.
  let splits = [(T.intercalate "." m, inner) | (m, inner) <- reverse (zip (L.inits parts) (L.tails parts)), not (null m)]
      parts = T.splitOn "." (T.pack target)
  exact <- if isFile then pure [(target, [])] else concat <$> for splits \(m, inner) -> map (,inner) <$> moduleFiles (sources <> roots) m
  found <- if null exact then map (,[]) <$> partialMatches (sources <> roots) (T.pack target) else pure exact
  case found of
    [] -> die $ "No file or module " <> target
    (path, inner) : _ -> do
      contents <- readText path >>= maybe (die ("Cannot read " <> path)) pure
      hPutStrLn stderr path
      let entries = [e | (headers, e) <- withHeaders (declarations contents), isFile || not e.private, inner `L.isPrefixOf` concatMap (.names) (headers <> [e | e.header])]
      when (null entries) $ die ("No module " <> T.unpack (T.intercalate "." inner) <> " in " <> path)
      let shown = if null words then entries else map onlyMatching (select matches entries)
      for_ shown \e ->
        T.putStrLn $ T.justifyRight 5 ' ' (T.pack (show e.line)) <> "  " <> T.replicate e.column " " <> (if e.private then "private " else "") <> shorten e.text
      when (null shown) $ hPutStrLn stderr "No declaration matches"
  where
    -- One module matches a part of a name: show it. Several: list them.
    partialMatches roots part = do
      files <- modulesContaining roots part
      case files of
        _ : _ : _ -> do
          hPutStrLn stderr $ show (length files) <> " modules match " <> T.unpack part <> ":"
          for_ (take 40 files) (T.putStrLn . fst)
          when (length files > 40) $ hPutStrLn stderr "Only the first 40 are listed"
          exitWith (ExitFailure 2)
        _ -> pure (map snd files)
    matches = \x -> any (`T.isInfixOf` x) words
    shorten t = if T.length t > 400 then T.take 400 t <> " …" else t
    -- `open M public using (…) renaming (…)` can have a hundred items
    onlyMatching e = case publicItems e.text of
      [] -> e
      items ->
        let unlisted = T.unwords (takeWhile (`notElem` directives) (T.words e.text))
         in e {text = unlisted <> " (" <> T.intercalate "; " [item | (x, item) <- items, matches x] <> ")"}
