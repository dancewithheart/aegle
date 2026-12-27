-- One loaded Agda that checks files on request, each in a forked child.
-- Usage: agda-server PIPE WARM.agda [AGDA OPTIONS]
-- A request is a line  OUT<TAB>FILE  on the named pipe. OUT receives the messages,
-- OUT.pid the process, and OUT.exit the exit code when the check has ended.
module Main (main) where

import Control.Concurrent (forkIO)
import Control.Exception (SomeException, displayException, try)
import Control.Monad
import Control.Monad.Except (catchError)
import Control.Monad.IO.Class
import System.Environment
import System.Directory (renameFile)
import System.Exit
import System.IO
import System.Mem (performMajorGC)
import System.Posix.IO
import System.Posix.Process

import Agda.Compiler.Backend (parseBackendOptions)
import Agda.Compiler.Builtin (builtinBackends)
import Agda.Interaction.Imports qualified as Imp
import Agda.Interaction.Options
import Agda.Main (runTCMPrettyErrors)
import Agda.Syntax.TopLevelModuleName (projectRoot)
import Agda.TypeChecking.Errors (renderError)
import Agda.TypeChecking.Monad
import Agda.Utils.FileName (absolute)

check :: CommandLineOptions -> FilePath -> TCM ()
check opts file = do
  resetState
  path <- liftIO (absolute file)
  src <- Imp.parseSource =<< srcFromPath path
  -- Changing the include directories forgets the loaded modules. Keep them:
  -- Agda uses a loaded module only after comparing its hash with the interface
  -- file, and its source hash with the source, found under the new directories.
  loaded <- getDecodedModules
  setCommandLineOptions' (projectRoot path (Imp.srcModuleName src)) opts
  setDecodedModules loaded
  Imp.raiseNonFatalErrors =<< Imp.typeCheckMain Imp.TypeCheck src

-- A bad request must not stop the server.
survive :: IO () -> IO ()
survive act = try act >>= either (\ e -> putStrLn ("request failed: " ++ displayException (e :: SomeException)) >> hFlush stdout) pure

-- Write a file so that a reader never sees it incomplete.
publish :: FilePath -> String -> IO ()
publish f s = writeFile (f ++ ".tmp") (s ++ "\n") >> renameFile (f ++ ".tmp") f

serve :: CommandLineOptions -> FilePath -> FilePath -> TCM ()
serve opts out file = TCM \ ref env -> survive do
  pid <- forkProcess do
    fd <- openFd out WriteOnly defaultFileFlags { creat = Just 0o644, trunc = True }
    _ <- dupTo fd stdOutput
    _ <- dupTo fd stdError
    let act = (check opts file >> pure ExitSuccess) `catchError` \ e -> do
                renderError e >>= liftIO . putStrLn
                pure (ExitFailure 42)
    r <- unTCM act ref env
    hFlush stdout
    exitImmediately r
  publish (out ++ ".pid") (show pid)
  void $ forkIO do
    r <- getProcessStatus True False pid
    publish (out ++ ".exit") $ show case r of
      Just (Exited ExitSuccess)     -> 0
      Just (Exited (ExitFailure n)) -> n
      Just (Terminated s _)         -> 128 + fromIntegral s
      _                             -> 1

main :: IO ()
main = do
  pipe : warm : args <- getArgs
  (_, opts) <- either (die . show) pure . fst . runOptM $
                 parseBackendOptions builtinBackends args defaultOptions
  runTCMPrettyErrors do
    check opts warm
    liftIO performMajorGC
    -- Open for reading and writing, so that the pipe never reports its end.
    h <- liftIO $ openFile pipe ReadWriteMode
    liftIO $ putStrLn "ready" >> hFlush stdout
    forever do
      l <- liftIO $ hGetLine h
      case break (== '\t') l of
        (out, _ : file) -> serve opts out file
        _               -> pure ()
