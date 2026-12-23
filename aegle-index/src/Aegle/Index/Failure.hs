-- | Indexing failures annotated with the work in progress.
module Aegle.Index.Failure
  ( IndexFailure (..),
    StoreFailure (..),
    NeedsTypeChecking (..),
    DefinitionFailure (..),
    withDefinitionContext,
    withModuleContext,
    withBuilderContext,
  )
where

import Aegle.Index.Progress
import Aegle.Prelude
import Agda.Syntax.Abstract.Name (QName)
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.TypeChecking.Errors (renderError)
import Agda.TypeChecking.Monad
import Control.Exception qualified as E
import Data.Text qualified as T

-- | A failure while translating a definition. 'withModuleContext' turns it
-- into an 'IndexFailure'.
data DefinitionFailure = DefinitionFailure
  { definition :: T.Text,
    cause :: T.Text
  }
  deriving stock (Show)
  deriving anyclass (Exception)

data IndexFailure = IndexFailure
  { library :: T.Text,
    phase :: Phase,
    source :: FilePath,
    definition :: Maybe T.Text,
    cause :: T.Text
  }
  deriving stock (Show)

-- | Saving to the database failed. This is not a problem of the module being
-- processed, so it aborts the run.
newtype StoreFailure = StoreFailure E.SomeException
  deriving stock (Show)

instance Exception StoreFailure where
  displayException (StoreFailure e) = E.displayException e

-- | Agda was about to type-check a module although only interfaces may be
-- loaded.
newtype NeedsTypeChecking = NeedsTypeChecking T.Text
  deriving stock (Show)
  deriving anyclass (Exception)

instance Exception IndexFailure where
  displayException IndexFailure {..} =
    T.unpack . T.unlines $
      [ "Indexing failed",
        "  library:    " <> library,
        "  phase:      " <> renderPhase phase,
        "  source:     " <> T.pack source
      ]
        ++ ["  definition: " <> d | Just d <- [definition]]
        ++ ["  cause:"]
        ++ map ("    " <>) (T.lines cause)

-- | Annotate synchronous failures with the name of the definition.
withDefinitionContext :: QName -> TCM a -> TCM a
withDefinitionContext name m = catchSync m \ex -> case E.fromException ex of
  Just (failure :: DefinitionFailure) -> liftIO $ E.throwIO failure
  Nothing -> do
    cause <- describe ex
    liftIO $ E.throwIO DefinitionFailure {definition = T.pack (prettyShow name), cause}

-- | Annotate synchronous failures with the library, phase and source file.
withModuleContext :: T.Text -> Phase -> FilePath -> TCM a -> TCM a
withModuleContext library phase source m = catchSync m \ex -> do
  for_ (E.fromException ex) \(failure :: StoreFailure) -> liftIO $ E.throwIO failure
  for_ (E.fromException ex) \(failure :: NeedsTypeChecking) -> liftIO $ E.throwIO failure
  case (E.fromException ex, E.fromException ex) of
    (Just (failure :: IndexFailure), _) -> liftIO $ E.throwIO failure
    (_, Just (DefinitionFailure {..})) ->
      liftIO $ E.throwIO IndexFailure {definition = Just definition, ..}
    _ -> do
      cause <- describe ex
      liftIO $ E.throwIO IndexFailure {definition = Nothing, ..}

-- | 'withModuleContext' for the database builder, which runs outside 'TCM'.
withBuilderContext :: T.Text -> Phase -> FilePath -> IO a -> IO a
withBuilderContext library phase source m =
  m `E.catch` \ex -> case (E.fromException ex, E.fromException ex) of
    (Just (e :: E.SomeAsyncException), _) -> E.throwIO e
    (_, Just (failure :: IndexFailure)) -> E.throwIO failure
    _ -> E.throwIO IndexFailure {definition = Nothing, cause = T.pack (displayException ex), ..}

-- | Render Agda errors in the current state; other exceptions as usual.
describe :: E.SomeException -> TCM T.Text
describe ex = case E.fromException ex of
  Just (err :: TCErr) -> T.pack <$> renderError err
  Nothing -> pure $ T.pack $ displayException ex

-- | Catch synchronous exceptions only; interrupts and timeouts pass through.
catchSync :: TCM a -> (E.SomeException -> TCM a) -> TCM a
catchSync m handler = TCM \r e ->
  unTCM m r e `E.catch` \ex -> case E.fromException ex of
    Just (_ :: E.SomeAsyncException) -> E.throwIO ex
    Nothing -> unTCM (handler ex) r e
