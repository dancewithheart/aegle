{-# OPTIONS --no-termination-check #-}

-- `iterate` has only variable patterns and a polymorphic result, so Aegle's
-- other transparency criteria accept it. Agda's weak-head reduction stops at
-- the neutral head `f`, but Aegle translates the body by reducing every
-- subterm, which would unfold `iterate` forever.
module Unchecked where

iterate : (A : Set) → (A → A) → A → A
iterate A f x = f (iterate A f x)
