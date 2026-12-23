module Aegle.Database.Backend
  ( Referent (..),
    LibraryItem (..),
    groupCopies,
    DefKind (..),
    DbReader (..),
    resolveNames,
    loadCandidates,
    Definition (..),
    Export (..),
    LibraryFragment (..),
    SourceModule (..),
    ModuleFragment (..),
    moduleContent,
    DbBuilder,
  )
where

import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Database.Feature
import Data.Map.Strict qualified as M
import Aegle.Prelude
import Control.Foldl qualified as Foldl
import Data.Text qualified as T

--------------------------------------------------------------------------------
-- Build operation

data Definition = Definition
  { name :: QName,
    kind :: DefKind,
    signature :: Type,
    originalSignature :: Type,
    feature :: AllFeature QName,
    body :: Maybe Term,
    moduleName :: ModuleName,
    position :: Int,
    -- | The definition that a module application copied to make this one.
    copyOf :: Maybe QName
  }
  deriving stock (Show, Generic)

data DefKind
  = DKPostulate
  | DKFunction
  | DKDatatype
  | DKRecord
  | DKConstructor
  | DKPrimitive
  deriving stock (Eq, Ord, Show, Enum, Bounded, Generic)
  deriving anyclass (NFData)

data Export = Export
  { canonicalName :: QName,
    exportAs :: QName
  }
  deriving stock (Show, Generic)

data LibraryFragment = LibraryFragment
  { definitions :: [Definition],
    exports :: [Export]
  }
  deriving stock (Show, Generic)
  deriving (Semigroup, Monoid) via Generically LibraryFragment

-- | A top-level source module of a library.
data SourceModule = SourceModule
  { library :: LibName,
    moduleName :: ModuleName
  }
  deriving stock (Eq, Ord, Show, Generic)

-- | The indexing result for one source module.
data ModuleFragment = ModuleFragment
  { source :: SourceModule,
    -- | Changes whenever the module, one of its transitive imports or the
    -- index format changes. See "Aegle.Index".
    fingerprint :: T.Text,
    -- | 'Nothing' if the module was skipped because it is already indexed
    -- with this fingerprint.
    content :: Maybe LibraryFragment
  }
  deriving stock (Show, Generic)

moduleContent :: ModuleFragment -> LibraryFragment
moduleContent = fold . (.content)

-- | Build database by consuming module fragments.
-- Note that exports in earlier fragments may refer to canonical names defined in later ones.
type DbBuilder m = Foldl.FoldM m ModuleFragment

--------------------------------------------------------------------------------
-- Read operation

data Referent = Referent
  { canonicalName :: QName,
    body :: Maybe Term
  }
  deriving stock (Show, Generic)

data LibraryItem = LibraryItem
  { canonicalName :: QName,
    kind :: DefKind,
    reexportedAs :: [QName],
    signature :: Type,
    originalSignature :: Type,
    moduleName :: ModuleName,
    position :: Int,
    -- | The definition that a module application copied to make this one.
    copyOf :: Maybe QName
  }
  deriving stock (Show, Generic)
  deriving anyclass (NFData)

-- | Group the results that are copies of one definition at one type: the same
-- origin, kind and type. Each group is represented by the definition that is
-- not a copy, if it is among the results, and lists the other names. Copies at
-- different types stay separate. The groups keep the order of the results.
groupCopies :: (a -> LibraryItem) -> [a] -> [(a, [QName])]
groupCopies item results =
  [ represent group
  | (_, group) <- sortOn fst (M.elems groups)
  ]
  where
    groups =
      M.fromListWith
        (\(i, new) (j, old) -> (min i j, old <> new))
        [ (key (item r), (i, [r]))
        | (i, r) <- zip [0 :: Int ..] results
        ]
    key LibraryItem {..} = (fromMaybe canonicalName copyOf, kind, originalSignature)
    represent group =
      let (originals, copies) = partition (isNothing . (.copyOf) . item) group
       in case originals <> copies of
            r : rs -> (r, map ((.canonicalName) . item) rs)
            [] -> impossible "groupCopies: empty group"

data DbReader m = DbReader
  { resolveNames ::
      forall t.
      (Traversable t) => t PQName -> m (t [Referent]),
    loadCandidates ::
      [T.Text] ->
      [Compat (FilterFeature PQName)] ->
      m [LibraryItem]
  }

-- | Resolve possibly-qualified names.
resolveNames :: (Traversable t) => DbReader m -> t PQName -> m (t [Referent])
resolveNames DbReader {..} = resolveNames

-- | Load library items
--   * whose names contain all the given texts as substrings
--   * whose type signatures match at least one of the given compatibilities.
--
-- Note that the compatibilities may contain unresolved names.
loadCandidates :: DbReader m -> [T.Text] -> [Compat (FilterFeature PQName)] -> m [LibraryItem]
loadCandidates DbReader {..} = loadCandidates
