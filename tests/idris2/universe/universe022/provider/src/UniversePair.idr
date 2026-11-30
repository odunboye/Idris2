module UniversePair

public export
boundedPair : (u, v : Level) -> (a : Type (lsuc u)) ->
              {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
boundedPair u v a = Pair a a
