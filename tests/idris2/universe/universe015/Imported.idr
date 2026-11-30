module Imported

import UniverseSource

data Small : Type 0 where
  MkSmall : Small

forward : (a : Type) -> Type
forward a = late a

small : Type 0
small = forward Small

large : Type 2
large = forward (Type 1)

badImport : Type 1
badImport = liftType (Type 1)

badForward : Type 1
badForward = forward (Type 1)
