-- | Export indexed declarations as JSON lines.
module Aegle.Cli.Export
  ( export,
    Command (..),
  )
where

import Aegle.Core.Isomorphism (nfIso)
import Aegle.Core.Name
import Aegle.Core.Term (Term (..), Unqualified (..))
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Control.Exception (bracket)
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.Text qualified as T
import Hasql.Connection
import Hasql.Connection.Setting
import Prettyprinter
import Prettyprinter.Render.Text (renderStrict)

newtype Command = Command
  { connSetting :: Setting
  }

-- | One JSON object per library item. @normal@ is the signature in Aegle's
-- normal form modulo its type isomorphisms, with qualified names; equal
-- @normal@ texts mean equal types up to those isomorphisms.
export :: Command -> IO ()
export Command {..} =
  bracket (either (fail . show) pure =<< acquire [connSetting]) release \conn -> do
    items <- exportItems conn
    for_ items \ExportedItem {..} -> do
      let render :: Doc () -> T.Text
          render = renderStrict . layoutCompact
          QName lib m x = canonicalName
      BL.putStrLn $
        JSON.encode $
          JSON.object
            [ "library" .= render (pretty lib),
              "module" .= render (pretty m),
              "name" .= render (pretty x),
              "kind" .= show kind,
              "signature" .= render (pretty (Unqualified originalSignature)),
              "normal" .= render (pretty (fst (nfIso [] signature))),
              "type" .= termJSON originalSignature,
              "normalType" .= termJSON (fst (nfIso [] signature)),
              "transparent" .= transparent,
              "definedIn" .= moduleName,
              "position" .= position,
              "sourceModule" .= sourceModule
            ]

-- | A term in the Pattern Lab IR shape: kind, attributes, ordered children.
-- Bound variables are de Bruijn indices; binder names are kept as attributes.
termJSON :: Term -> JSON.Value
termJSON = \case
  Var (Index i) -> node "bvar" ["index" .= i] []
  Opaque (QName l m x) ->
    node "const" ["name" .= (render (pretty m) <> "." <> render (pretty x)), "library" .= render (pretty l)] []
  U -> node "agda_sort" [] []
  Pi x a b -> node "pi" ["binder_name" .= render (pretty x)] [("domain", a), ("body", b)]
  Lam x t -> node "lam" ["binder_name" .= render (pretty x)] [("body", t)]
  App f a -> node "app" [] [("fn", f), ("arg", a)]
  Sigma x a b -> node "sigma" ["binder_name" .= render (pretty x)] [("domain", a), ("body", b)]
  Pair a b -> node "pair" [] [("fst", a), ("snd", b)]
  Proj1 t -> node "proj1" [] [("struct", t)]
  Proj2 t -> node "proj2" [] [("struct", t)]
  where
    node k attrs children =
      JSON.object
        [ "k" .= (k :: T.Text),
          "a" .= JSON.object attrs,
          "c" .= [JSON.object ["r" .= (r :: T.Text), "t" .= termJSON t] | (r, t) <- children]
        ]
    render :: Doc () -> T.Text
    render = renderStrict . layoutCompact
