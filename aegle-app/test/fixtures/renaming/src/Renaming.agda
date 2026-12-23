-- The standard library derives the laws of ⊓ and ⊔ in this way.
module Renaming where

module Law (A : Set) where
  same : A → A
  same x = x

module Dual (A : Set) where
  private module L = Law A
  open L public using () renaming (same to dual)

data One : Set where
  one : One

private
  module Left = Law One
  module Right = Dual One

open Left public using () renaming (same to left)
open Right public using () renaming (dual to right)
