module InferredBoundsRejected

import InferredBounds

badFirst : Type 2
badFirst = chain lzero lzero (lsuc (lsuc lzero)) (Type 0)

badSecond : Type 0
badSecond = chain lzero (lsuc lzero) lzero (Type 0)

dropsSecond : (u, v, w : Level) -> (a : Type (lsuc u)) ->
              {auto 0 first : LevelLTE (lsuc u) v} -> Type w
dropsSecond = chain

caseBad : Type 0
caseBad = chainCase True lzero (lsuc lzero) lzero (Type 0)

adapt : (u, v : Level) -> (a : Type (lsuc u)) ->
        {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
adapt u v a = a

needsVoid : (v, w : Level) -> (a : Type v) -> {auto 0 bad : Void} -> Type w
needsVoid v w a = Nat

halfQualified : (u, v, w : Level) -> (a : Type (lsuc u)) -> Type w
halfQualified u v w a =
  let intermediate = adapt u v a
      result = needsVoid v w intermediate
  in result

cycle : (u : Level) -> (a : Type (lsuc u)) -> Type u
cycle u a = let result = adapt u u a in result

clauseBad : Type 0
clauseBad = chainClauses False lzero (lsuc lzero) lzero (Type 0)

directBad : Type 0
directBad = directCase True (lsuc lzero) lzero (Type 0)

bothBad : Type 0
bothBad = forwardBoth lzero (lsuc lzero) lzero (Type 0)

maxBad : Type 0
maxBad = forwardMax lzero (lsuc lzero) lzero (Type 0)
