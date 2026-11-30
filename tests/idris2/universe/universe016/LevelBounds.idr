module LevelBounds

export
widen : (u, v : Level) -> (a : Type (lsuc u)) ->
        (0 bound : LevelLTE (lsuc u) v) -> Type v
widen u v a bound = a

export
widenAuto : (u, v : Level) -> (a : Type (lsuc u)) ->
            {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
widenAuto u v a = a
