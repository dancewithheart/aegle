-- Prototype: load the imports of a warm file once, then check each file named
-- on standard input in a forked child, which shares the loaded modules.
-- Usage: agda-fork WARM.agda [AGDA OPTIONS]   (one absolute path per line)
module Main (main) where

import Control.Monad
import Control.Monad.Except (catchError)
import Control.Monad.IO.Class
import System.Environment
import System.Exit
import System.IO
import System.Mem (performMajorGC)
import System.Posix.IO
import System.Posix.Process
import GHC.Clock (getMonotonicTime)

import Agda.Compiler.Builtin (builtinBackends)
import Agda.Interaction.Imports qualified as Imp
import Agda.Interaction.Options
import Agda.Compiler.Backend (parseBackendOptions)
import Agda.Syntax.TopLevelModuleName (projectRoot)
import Agda.Main (runTCMPrettyErrors)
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

timed :: String -> TCM a -> TCM a
timed what act = do
  t0 <- liftIO getMonotonicTime
  x  <- act
  t1 <- liftIO getMonotonicTime
  liftIO $ putStrLn (what ++ " " ++ show (t1 - t0)) >> hFlush stdout
  pure x

main :: IO ()
main = do
  warm : args <- getArgs
  (_, opts) <- either (die . show) pure . fst . runOptM $
                 parseBackendOptions builtinBackends args defaultOptions
  runTCMPrettyErrors $ do
    timed "loaded" $ check opts warm
    timed "collected" $ liftIO performMajorGC
    files <- liftIO $ lines <$> getContents
    pids <- forM files \ f -> TCM \ ref env -> forkProcess do
      out <- openFd (f ++ ".out") WriteOnly
               defaultFileFlags { creat = Just 0o644, trunc = True }
      _ <- dupTo out stdOutput
      _ <- dupTo out stdError
      let act = (timed "checked" (check opts f) >> pure ExitSuccess)
                  `catchError` \ e -> do
                    renderError e >>= liftIO . putStrLn
                    pure (ExitFailure 42)
      r <- unTCM act ref env
      hFlush stdout
      exitImmediately r
    liftIO $ forM_ (zip files pids) \ (f, p) -> do
      r <- getProcessStatus True False p
      putStrLn (f ++ " " ++ show r) >> hFlush stdout
