-- Agda drops the arguments A and M of prod in terms, because they are the
-- parameters of the type of the next argument.
module Parameters where

record Magma (A : Set) : Set where
  field mul : A → A → A

data Same {A : Set} (x : A) : A → Set where
  refl : Same x x

module Pointwise {A : Set} (M : Magma A) where
  open Magma M

  prod : (A → A) → (A → A) → A → A
  prod f g x = mul (f x) (g x)

  square : (A → A) → A → A
  square f = prod f f

  unfolded : ∀ f → Same (prod (square f) f) (prod (prod f f) f)
  unfolded f = refl
