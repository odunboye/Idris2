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
