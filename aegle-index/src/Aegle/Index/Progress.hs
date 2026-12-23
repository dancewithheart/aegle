-- | Progress events emitted by the indexer.
module Aegle.Index.Progress
  ( Phase (..),
    Problem (..),
    ProblemKind (..),
    renderKind,
    Event (..),
    Step (..),
    Reporter,
    silentReporter,
    renderPhase,
    renderEvent,
  )
where

import Aegle.Prelude
import Data.Text qualified as T
import Numeric (showFFloat)

-- | Each library is traversed twice. A library is traversed for translation
-- again if a later library changes what is transparent in it.
data Phase
  = -- | Load interfaces, decide transparency and record module origins.
    Collect
  | -- | Translate definitions and pass them to the database builder.
    Translate
  deriving stock (Eq, Ord, Show, Generic)

-- | Why a module is not, or not completely, indexed. It is retried by every
-- later run.
data Problem = Problem
  { kind :: ProblemKind,
    phase :: Phase,
    detail :: T.Text
  }
  deriving stock (Eq, Show, Generic)

data ProblemKind
  = -- | An error, or the heap limit.
    Failed
  | -- | The module time limit was exceeded.
    TimedOut
  | -- | An imported module could not be loaded, so this one was not tried.
    Blocked
  | -- | Loading would have type-checked a module, which was not allowed.
    NoInterface
  deriving stock (Eq, Ord, Show, Generic)

renderKind :: ProblemKind -> T.Text
renderKind = \case
  Failed -> "failed"
  TimedOut -> "timed-out"
  Blocked -> "blocked"
  NoInterface -> "no-interface"

data Event = Event
  { library :: T.Text,
    phase :: Phase,
    step :: Step
  }
  deriving stock (Eq, Show, Generic)

data Step
  = -- | Number of source files.
    LibraryStarted Int
  | -- | 1-based position, number of source files, source file.
    ModuleStarted Int Int FilePath
  | -- | 1-based position, number of source files, source file, seconds.
    ModuleFinished Int Int FilePath Double
  | -- | The file contains only bare @import@ declarations. It is recorded empty
    -- and is not typechecked. @open import@ is not skipped.
    ModuleSkipped Int Int FilePath Double
  | -- | The module is unchanged since it was last processed in this phase. It
    -- is not loaded.
    ModuleCached Int Int FilePath
  | -- | 1-based position, number of source files, source file, what is wrong.
    ModuleIncomplete Int Int FilePath Problem
  | -- | Qualified name, seconds. Emitted in the 'Translate' phase only.
    DefinitionTranslated T.Text Double
  | -- | The translation exceeded the time limit; it is retried with all
    -- definitions opaque.
    DefinitionTimedOut T.Text
  | -- | The opaque translation also exceeded the time limit; the definition
    -- is not indexed.
    DefinitionSkipped T.Text
  | -- | Number of source files, seconds.
    LibraryFinished Int Double
  deriving stock (Eq, Show, Generic)

type Reporter = Event -> IO ()

silentReporter :: Reporter
silentReporter _ = pure ()

renderPhase :: Phase -> T.Text
renderPhase = \case
  Collect -> "collect"
  Translate -> "translate"

renderEvent :: Event -> T.Text
renderEvent Event {..} =
  T.unwords $ library : renderPhase phase : case step of
    LibraryStarted n -> ["start", count n "files"]
    ModuleStarted i n path -> ["start", position i n, T.pack path]
    ModuleFinished i n path secs -> ["done", position i n, T.pack path, seconds secs]
    ModuleSkipped i n path secs -> ["import-only", position i n, T.pack path, seconds secs]
    ModuleCached i n path -> ["cached", position i n, T.pack path]
    ModuleIncomplete i n path problem ->
      [renderKind problem.kind, position i n, T.pack path, T.unwords (T.words problem.detail)]
    DefinitionTranslated name secs -> ["definition", name, seconds secs]
    DefinitionTimedOut name -> ["timeout", name, "(retrying with all definitions opaque)"]
    DefinitionSkipped name -> ["skipped", name, "(opaque translation also timed out)"]
    LibraryFinished n secs -> ["done", count n "files", seconds secs]
  where
    position i n = T.pack (show i) <> "/" <> T.pack (show n)
    count n what = T.pack (show n) <> " " <> what
    seconds s = T.pack (showFFloat (Just 3) s "s")
