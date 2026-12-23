-- Agda drops the arguments A and M of prod in terms, because they are the
-- parameters of the type of the next argument.
module Parameters where

record Magma (A : Set) : Set where
  field mul : A → A → A

data Same {A : Set} (x : A) : A → Set where
  refl : Same x x

-- The laws of a known magma are stated with its operation.
module Laws {A : Set} (M : Magma A) where
  open Magma M
  itself : ∀ x y → Same (mul x y) (mul x y)
  itself x y = refl

module _ {A : Set} where
  first : A → A → A
  first x _ = x

  firstMagma : Magma A
  firstMagma = record { mul = first }

  secondMagma : Magma A
  secondMagma = record { mul = λ _ y → y }

  open Laws firstMagma public renaming (itself to same-first)
  open Laws secondMagma public renaming (itself to same-second)

module Pointwise {A : Set} (M : Magma A) where
  open Magma M

  prod : (A → A) → (A → A) → A → A
  prod f g x = mul (f x) (g x)

  square : (A → A) → A → A
  square f = prod f f

  unfolded : ∀ f → Same (prod (square f) f) (prod (prod f f) f)
  unfolded f = refl
