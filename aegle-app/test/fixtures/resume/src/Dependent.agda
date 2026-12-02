module Dependent where

open import Base

const : Unit → Unit → Unit
const x _ = x
