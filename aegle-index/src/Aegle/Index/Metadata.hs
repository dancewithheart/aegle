-- | What collecting a module records, and the hashes that decide whether a
-- record or a translation is still current. Everything here is pure and is
-- computed without loading interfaces.
--
-- A translation of module @m@ depends on
--
-- 1. the source of @m@ and of every module it imports transitively, with the
--    names and @.agda-lib@ files of their libraries ('closureKey');
-- 2. the transparent definitions that are visible in @m@ ('fingerprintOf').
--    A library configured later can make a definition of an earlier library
--    transparent by re-exporting it, so (1) does not determine (2).
module Aegle.Index.Metadata
  ( TransparentKey (..),
    Collected (..),
    Row (..),
    encodeRow,
    decodeRow,
    Graph (..),
    closureKey,
    closure,
    stampOf,
    fingerprintOf,
    hashShown,
  )
where

import Aegle.Prelude
import Agda.Utils.Hash (Hash, combineHashes, hashText)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.Lazy qualified as TL

-- | A transparent definition, identified so that it can be stored.
data TransparentKey = TransparentKey
  { -- | The top-level module whose interface contains the definition.
    home :: T.Text,
    -- | Agda's @NameId@. Interfaces refer to imported names by it, so it is
    -- stable while the source is. Rendered names are not unique: copies made
    -- by module applications can share name and binding site.
    nameId :: T.Text
  }
  deriving stock (Eq, Ord, Show, Read)

-- | The result of collecting one module.
data Collected = Collected
  { -- | 'stampOf' at the time of collection.
    stamp :: Hash,
    cubical :: Bool,
    importOnly :: Bool,
    -- | Public names of the module that are transparent.
    transparent :: S.Set TransparentKey,
    -- | Public names excluded by the configuration.
    excluded :: S.Set T.Text
  }
  deriving stock (Show, Read)

-- | The stored metadata of one module. Imports are known as soon as some
-- module that imports it has been loaded; 'collected' only once the module
-- itself has been collected.
data Row = Row
  { sourceHash :: Hash,
    imports :: [T.Text],
    collected :: Maybe Collected
  }
  deriving stock (Show, Read)

encodeRow :: Row -> T.Text
encodeRow = T.pack . show

decodeRow :: T.Text -> Maybe Row
decodeRow = readMaybe . T.unpack

-- | The import graph of the modules whose 'Row' matches the current source.
data Graph = Graph
  { -- | Per module, a hash of everything local to it: source, library,
    -- @.agda-lib@ file, Agda and index format versions.
    nodes :: M.Map T.Text Hash,
    rows :: M.Map T.Text Row
  }

-- | Merkle hash of a module and its transitive imports. 'Nothing' while the
-- imports of some module in the closure are unknown. The first argument
-- memoises successful results; they stay valid because the rows of unchanged
-- sources do not change.
closureKey :: Graph -> M.Map T.Text Hash -> T.Text -> (Maybe Hash, M.Map T.Text Hash)
closureKey graph memo m = case M.lookup m memo of
  Just key -> (Just key, memo)
  Nothing -> case (M.lookup m graph.nodes, M.lookup m graph.rows) of
    (Just node, Just row) -> go memo [] row.imports
      where
        go acc ks [] = let key = combineHashes (node : reverse ks) in (Just key, M.insert m key acc)
        go acc ks (i : is) = case closureKey graph acc i of
          (Just k, acc') -> go acc' (k : ks) is
          -- Failures are not memoised, since a row can be added later. Going
          -- on would visit every path to the unknown module.
          (Nothing, acc') -> (Nothing, acc')
    _ -> (Nothing, memo)

-- | A module and its transitive imports.
closure :: Graph -> T.Text -> S.Set T.Text
closure graph = go S.empty . pure
  where
    go seen [] = seen
    go seen (m : ms)
      | m `S.member` seen = go seen ms
      | otherwise =
          go (S.insert m seen) (maybe [] (.imports) (M.lookup m graph.rows) ++ ms)

-- | Collection decides transparency, so it also depends on the policy of the
-- module's library.
stampOf :: Hash -> Hash -> Hash
stampOf policy key = combineHashes [policy, key]

-- | The key of a translation: the closure and the transparent definitions
-- visible in it, given all transparent definitions grouped by home module.
fingerprintOf :: Graph -> M.Map T.Text (S.Set TransparentKey) -> T.Text -> Hash -> Hash
fingerprintOf graph transparent m key =
  combineHashes [key, hashShown (S.toAscList visible)]
  where
    visible = S.unions (M.restrictKeys transparent (closure graph m))

hashShown :: (Show a) => a -> Hash
hashShown = hashText . TL.pack . show
