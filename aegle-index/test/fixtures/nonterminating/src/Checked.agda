-- A terminating, non-recursive type alias stays transparent.
module Checked where

Pred : Set → Set₁
Pred A = A → Set
