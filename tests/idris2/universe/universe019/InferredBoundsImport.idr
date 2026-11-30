module InferredBoundsImport

import InferredBounds

good : Type 2
good = chain lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)

useChain : ((u, v, w : Level) -> (a : Type (lsuc u)) ->
           {auto 0 first : LevelLTE (lsuc u) v} ->
           {auto 0 second : LevelLTE v w} -> Type w) -> Type 2
useChain f = f lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)

higherOrder : Type 2
higherOrder = useChain chain

caseGood : Type 2
caseGood = chainCase False lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)

clausesGood : Type 2
clausesGood = chainClauses True lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)

directGood : Type 1
directGood = directCase False lzero (lsuc lzero) Nat

bothGood : Type 2
bothGood = forwardBoth lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)

maxGood : Type 1
maxGood = forwardMax lzero (lsuc lzero) (lsuc lzero) (Type 0)
