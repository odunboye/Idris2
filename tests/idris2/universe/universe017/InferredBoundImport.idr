module InferredBoundImport

import InferredBound

good : Type 1
good = widen lzero (lsuc lzero) (Type 0)

higherOrder : ((u, v : Level) -> (a : Type (lsuc u)) ->
               {auto 0 bound : LevelLTE (lsuc u) v} -> Type v) -> Type 1
higherOrder f = f lzero (lsuc lzero) (Type 0)

keepsBound : Type 1
keepsBound = higherOrder widen

branchTrue : Type 1
branchTrue = widenBy True lzero (lsuc lzero) (Type 0)

branchFalse : Type 1
branchFalse = widenBy False lzero (lsuc lzero) (Type 0)

manualGood : Type 1
manualGood = manual lzero (lsuc lzero) (Type 0)

forwardGood : Type 1
forwardGood = forward lzero (lsuc lzero) (Type 0)

unboundedGood : Type 0
unboundedGood = stillUnbounded lzero lzero (Type 0)

letGood : Type 1
letGood = forwardLet lzero (lsuc lzero) (Type 0)

letHigherOrder : Type 1
letHigherOrder = higherOrder forwardLet

unboundedLetGood : Type 0
unboundedLetGood = unboundedLet lzero lzero (Type 0)
