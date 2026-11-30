module Recursive

data Count = Zero | Next Count

data Small : Type 0 where
  MkSmall : Small

liftRepeated : Count -> (a : Type) -> Type
liftRepeated Zero a = a -> a
liftRepeated (Next n) a = liftRepeated n a

small : Type 0
small = liftRepeated (Next Zero) Small

large : Type 2
large = liftRepeated (Next Zero) (Type 1)

bad : Type 1
bad = liftRepeated (Next Zero) (Type 1)
left : Count -> (a : Type) -> Type
right : Count -> (a : Type) -> Type

left Zero a = a -> a
left (Next n) a = right n a

right Zero a = a
right (Next n) a = left n a

mutualLarge : Type 2
mutualLarge = right (Next Zero) (Type 1)

mutualBad : Type 1
mutualBad = right (Next Zero) (Type 1)
