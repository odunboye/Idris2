module EarlyCall

liftType : (a : Type) -> Type

early : Type 1
early = liftType (Type 1)

liftType a = a -> a
