module SwappedLevels

export
explicitSwap : (u, v : Level) -> (a : Type (lsuc u)) ->
               {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
explicitSwap v u item = item

export
inferredSwap : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
inferredSwap v u item = item

export
shadow : (u, v : Level) -> (a : Type (lsuc u)) ->
         (0 bound : LevelLTE (lsuc u) v) -> Type v
shadow u v a bound = let u : Level = v in a
