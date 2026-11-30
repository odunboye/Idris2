module InferredBoundRejected

import InferredBound

bad : Type 0
bad = widen lzero lzero (Type 0)

escape : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
escape = widen

badCycle : (u : Level) -> (a : Type (lsuc u)) -> Type u
badCycle u a = a

branchBad : Type 0
branchBad = widenBy False lzero lzero (Type 0)

forwardBad : Type 0
forwardBad = forward lzero lzero (Type 0)

stricter : (u, v : Level) -> (a : Type (lsuc u)) ->
           {auto 0 bound : LevelLTE (lsuc (lsuc u)) v} -> Type v
stricter u v a = Nat

wrongBound : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
wrongBound u v a = stricter u v a
