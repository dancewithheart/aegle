module Aegle.Index.Translate
  ( Transl,
    Config (..),
    runTransl,
    addContextAndRenaming,
    translateDBVar,
    withAllDefsOpaque,
    isTransparentDef,
    reduceTransparentDef,
    memoized,
    lookupModuleOrigin,
    topLevelModuleOf,
    isErasable,
    definitionStep,
  )
where

import Aegle.Core.Name qualified as TS
import Aegle.Core.Term qualified as TS (Term)
import Data.IORef
import Aegle.Index.Utils (aegleError)
import Aegle.Prelude
import Agda.Compiler.Backend hiding (Args, initEnv, topLevelModuleName)
import Agda.Interaction.Library.Base
import Agda.Syntax.Common
import Agda.Syntax.Internal hiding (arity, termSize)
import Agda.TypeChecking.Level
import Agda.TypeChecking.Pretty (prettyTCM, vcat, (<+>))
import Agda.TypeChecking.Reduce
import Agda.TypeChecking.Substitute as Agda
import Agda.TypeChecking.Telescope
import Agda.Utils.Impossible (__IMPOSSIBLE__)
import Agda.Utils.Monad
import Data.IntMap qualified as IM
import Data.List (inits)
import Data.Map.Strict qualified as M
import Aegle.Index.Failure (withDefinitionContext)
import Agda.Syntax.Common.Pretty (prettyShow)
import Data.Set qualified as S
import Data.Text qualified as T
import Aegle.Index.Progress
import GHC.Clock (getMonotonicTime)
import System.Timeout (timeout)

--------------------------------------------------------------------------------
-- Monad for translation

type Transl = ReaderT Env TCM

data Env = Env
  { -- | Context size after erasure. See 'isErasable' for what is erased.
    contextSizeAfterErasure :: Int,
    -- | De Bruijn level → De Bruijn level after erasure
    renaming :: IM.IntMap Int,
    -- | Set of transparent definitions (already resolved)
    transparentDefs :: S.Set QName,
    -- | The library of each indexed top-level module
    moduleOrigins :: M.Map T.Text LibName,
    -- | Called with the definition-level progress steps
    reportStep :: Step -> IO (),
    -- | Time limit for translating one definition, in seconds
    definitionTimeout :: Maybe Double,
    -- | Translations of the applications seen in the current definition
    memo :: IORef Memo
  }

-- | A translation depends on the term, the context it is in and the set of
-- transparent definitions. Each extension of the context has its own
-- checkpoint, and the table is replaced when the transparent set changes.
type Memo = M.Map (CheckpointId, Term) TS.Term

data Config = Config
  { -- | Set of transparent definitions (already resolved)
    transparentDefs :: S.Set QName,
    -- | The library of each indexed top-level module
    moduleOrigins :: M.Map T.Text LibName,
    -- | Called with the definition-level progress steps
    reportStep :: Step -> IO (),
    -- | Time limit for translating one definition, in seconds
    definitionTimeout :: Maybe Double
  }

runTransl :: Config -> Transl a -> TCM a
runTransl Config {..} m = do
  memo <- liftIO $ newIORef mempty
  runReaderT m
    $ Env
      { contextSizeAfterErasure = 0,
        renaming = mempty,
        ..
      }

--------------------------------------------------------------------------------
-- Transl interface

-- | Extend both Agda's and our context and save the de Bruijn level association.
addContextAndRenaming :: (AddContext (name, Dom Type)) => (name, Dom Type) -> Transl a -> Transl a
addContextAndRenaming ctxElt m = do
  ctxSize <- getContextSize
  local
    ( \env ->
        env
          { contextSizeAfterErasure = env.contextSizeAfterErasure + 1,
            renaming = IM.insert ctxSize env.contextSizeAfterErasure env.renaming
          }
    )
    $ addContext ctxElt m

-- | Translate a de Bruijn index from Agda into ours according to the current renaming.
translateDBVar :: Nat -> Transl TS.Index
translateDBVar ix = do
  ctxSize <- getContextSize
  asks \env -> do
    let lvl = ctxSize - ix - 1
        lvl' = IM.findWithDefault __IMPOSSIBLE__ lvl env.renaming
        ix' = env.contextSizeAfterErasure - lvl' - 1
    TS.Index ix'

withAllDefsOpaque :: Transl a -> Transl a
withAllDefsOpaque m = withEmptyMemo $ local (\Env {..} -> Env {transparentDefs = mempty, ..}) m

withEmptyMemo :: Transl a -> Transl a
withEmptyMemo m = do
  memo <- liftIO $ newIORef mempty
  local (\Env {memo = _, ..} -> Env {..}) m

-- | Translate a term once in each context. Module application substitutes the
-- module arguments into every type of the copy, so that the same large subterm
-- occurs many times. The occurrences share one translation.
memoized :: Term -> Transl TS.Term -> Transl TS.Term
memoized v translate = do
  table <- asks (.memo)
  checkpoint <- viewTC eCurrentCheckpoint
  let key = (checkpoint, v)
  liftIO (M.lookup key <$> readIORef table) >>= \case
    Just t -> pure t
    Nothing -> do
      t <- translate
      liftIO $ modifyIORef' table (M.insert key t)
      pure t

isTransparentDef :: QName -> Transl Bool
isTransparentDef x = asks \env -> x `S.member` env.transparentDefs

reduceTransparentDef :: Term -> Transl Term
reduceTransparentDef t = do
  ds <- asks \env -> OnlyReduceDefs env.transparentDefs
  locallyReduceDefs ds $ reduce t

lookupModuleOrigin :: ModuleName -> Transl LibName
lookupModuleOrigin m = do
  origins <- asks (.moduleOrigins)
  case topLevelModuleOf origins m of
    Just (_, lib) -> pure lib
    Nothing ->
      aegleError $
        vcat
          [ "Module" <+> prettyTCM m <+> "does not belong to any indexed library.",
            "Add the library that contains it to the configuration file."
          ]

-- | The longest prefix of a module name that is a top-level module in the map,
-- with its value.
topLevelModuleOf :: M.Map T.Text a -> ModuleName -> Maybe (T.Text, a)
topLevelModuleOf modules m =
  asum
    [ (name,) <$> M.lookup name modules
    | prefix <- reverse (drop 1 (inits parts)),
      let name = T.intercalate "." prefix
    ]
  where
    parts = map (T.pack . prettyShow . nameConcrete) (mnameToList m)

-- | Translate one definition: time it, report it and annotate failures.
--
-- With a time limit, a translation that exceeds it is retried with all
-- definitions, including this one, opaque, so that the definition stays
-- searchable; if that also exceeds the limit, the definition is skipped. The limit is enforced by an
-- asynchronous exception. Translation only reads Agda's state and changes its
-- environment locally, so interrupting it leaves the state consistent.
definitionStep :: QName -> Transl (Maybe a) -> Transl (Maybe a)
definitionStep qname m = do
  Env {reportStep, definitionTimeout} <- ask
  let name = T.pack (prettyShow qname)
      run = mapReaderT (withDefinitionContext qname)
      limited act = case definitionTimeout of
        Nothing -> Just <$> run act
        Just secs -> mapReaderT (timeoutTCM (round (secs * 1e6))) (run act)
  start <- liftIO getMonotonicTime
  result <-
    limited (withEmptyMemo m) >>= \case
      Just result -> pure result
      Nothing -> do
        liftIO $ reportStep $ DefinitionTimedOut name
        limited (withAllDefsOpaque m) >>= \case
          Just result -> pure result
          Nothing -> Nothing <$ liftIO (reportStep $ DefinitionSkipped name)
  end <- liftIO getMonotonicTime
  liftIO $ reportStep $ DefinitionTranslated name (end - start)
  pure result

-- | Run a type-checking action with a time limit in microseconds.
timeoutTCM :: Int -> TCM a -> TCM (Maybe a)
timeoutTCM us m = TCM \r e -> timeout us (unTCM m r e)

--------------------------------------------------------------------------------
-- Erase level/size

-- | Determine whether it is ok to erase arguments of this type.
isErasable :: Type -> Transl Bool
isErasable a = do
  TelV tel b <- telView a
  addContext tel
    $ orM
      [ isLevelType b,
        isJust <$> isSizeType b
      ]
