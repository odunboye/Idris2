module SwappedLevelsImport

import SwappedLevels

explicitGood : Type 1
explicitGood = explicitSwap lzero (lsuc lzero) (Type 0)

inferredGood : Type 1
inferredGood = inferredSwap lzero (lsuc lzero) (Type 0)

inferredBad : Type 0
inferredBad = inferredSwap lzero lzero (Type 0)

shadowGood : Type 1
shadowGood = shadow lzero (lsuc lzero) (Type 0) (LevelLTESucc LevelLTEZero)

shadowBad : (u, v : Level) -> (a : Type u) -> Type v
shadowBad u v a = let u : Level = v in a

useRenamed : ((lo, hi : Level) -> (item : Type (lsuc lo)) ->
              {auto 0 witness : LevelLTE (lsuc lo) hi} -> Type hi) -> Type 1
useRenamed fn = fn lzero (lsuc lzero) (Type 0)

alphaGood : Type 1
alphaGood = useRenamed explicitSwap

passSwapped : (u, v : Level) -> (a : Type (lsuc v)) ->
              {auto 0 witness : LevelLTE (lsuc v) u} -> Type u
passSwapped u v a = explicitSwap v u a

passNamed : (u, v : Level) -> (a : Type (lsuc v)) ->
            {auto 0 witness : LevelLTE (lsuc v) u} -> Type u
passNamed u v a = explicitSwap {u = v} {v = u} {a = a}

keepOuter : (u : Level) -> ((v : Level) -> Type u -> Type u) ->
            (v : Level) -> Type u -> Type u
keepOuter u f = f

nestedOuter : (v : Level) -> ((w : Level) -> Type v -> Type v) ->
              (w : Level) -> Type v -> Type v
nestedOuter v f = keepOuter v f
