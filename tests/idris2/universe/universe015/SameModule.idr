module SameModule

data Small : Type 0 where
  MkSmall : Small

liftType : (a : Type) -> Type
late : (a : Type) -> Type
late a = liftType a

liftType a = a -> a

small : Type 0
small = late Small

large : Type 2
large = late (Type 1)

bad : Type 1
bad = liftType (Type 1)

badLate : Type 1
badLate = late (Type 1)
