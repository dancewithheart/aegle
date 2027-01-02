-- A small literal and one too large to expand into unary.
module Literals where

open import Agda.Builtin.Nat

data Box : Nat → Set where
  box : (n : Nat) → Box n

small : Box 3 → Box 3
small b = b

large : Box 10000000 → Box 10000000
large b = b
