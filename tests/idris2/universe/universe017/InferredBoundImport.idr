module InferredBoundImport

import InferredBound

good : Type 1
good = widen lzero (lsuc lzero) (Type 0)

higherOrder : ((u, v : Level) -> (a : Type (lsuc u)) ->
               {auto 0 bound : LevelLTE (lsuc u) v} -> Type v) -> Type 1
higherOrder f = f lzero (lsuc lzero) (Type 0)

keepsBound : Type 1
keepsBound = higherOrder widen
