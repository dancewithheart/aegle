-- | What the indexer persists besides the module fragments.
module Aegle.Index.Store
  ( Store (..),
    noStore,
  )
where

import Aegle.Core.Name qualified as Core
import Aegle.Database.Backend (SourceModule)
import Aegle.Index.Progress (Problem)
import Aegle.Prelude
import Data.Map.Strict qualified as M
import Data.Text qualified as T

-- | Persistence of collection metadata, problems and library completion. Every action
-- must be atomic, so that the indexer can be interrupted between any two.
data Store = Store
  { -- | All stored metadata. The text is opaque to the store.
    loadMetadata :: IO (M.Map SourceModule T.Text),
    -- | Insert or replace the metadata of one module.
    saveMetadata :: SourceModule -> T.Text -> IO (),
    -- | Forget the problems of a library's modules, before trying them again.
    libraryStarted :: Core.LibName -> IO (),
    saveProblem :: SourceModule -> Problem -> IO (),
    -- | Every module of the library has been passed to the database builder.
    -- The argument lists all modules of the library; data of its other
    -- modules is obsolete.
    libraryFinished :: Core.LibName -> [SourceModule] -> IO ()
  }

-- | Persist nothing: every module is collected again.
noStore :: Store
noStore =
  Store
    { loadMetadata = pure mempty,
      saveMetadata = \_ _ -> pure (),
      libraryStarted = \_ -> pure (),
      saveProblem = \_ _ -> pure (),
      libraryFinished = \_ _ -> pure ()
    }
