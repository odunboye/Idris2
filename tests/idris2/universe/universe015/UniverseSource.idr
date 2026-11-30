module UniverseSource

export
liftType : (a : Type) -> Type
liftType a = a -> a

privateLift : (a : Type) -> Type

middle : (a : Type) -> Type
middle a = privateLift a

-- The called body is checked later and stays private to this module.
export
late : (a : Type) -> Type
late a = middle a

privateLift a = a -> a
