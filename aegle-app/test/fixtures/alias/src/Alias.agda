module Alias where

module Types where
  Endo : Set → Set
  Endo A = A → A

idEndo : (A : Set) → Types.Endo A
idEndo A x = x
