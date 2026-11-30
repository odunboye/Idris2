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

inferredStricter : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
inferredStricter u v a = stricter u v a

validStricter : Type 2
validStricter = inferredStricter lzero (lsuc (lsuc lzero)) (Type 0)

wrongBound : Type 1
wrongBound = inferredStricter lzero (lsuc lzero) (Type 0)

letBad : Type 0
letBad = forwardLet lzero lzero (Type 0)

letEscape : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
letEscape = forwardLet

needsVoid : (u, v : Level) -> (a : Type (lsuc u)) ->
            {auto 0 missing : Void} -> Type v
needsVoid u v a = Nat

otherGoal : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
otherGoal u v a = let result = needsVoid u v a in result
