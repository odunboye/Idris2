module RecursiveLevels

export
repeatLevel : (steps : Nat) -> (u, v : Level) -> (a : Type (lsuc u)) ->
              {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
repeatLevel Z u v a = a
repeatLevel (S steps) u v a = repeatLevel steps u v a

mutual
  export
  evenLevel : (steps : Nat) -> (u, v : Level) -> (a : Type (lsuc u)) ->
              {auto 0 bound : LevelLTE (lsuc u) v} -> Type v

  export
  oddLevel : (steps : Nat) -> (u, v : Level) -> (a : Type (lsuc u)) ->
             {auto 0 bound : LevelLTE (lsuc u) v} -> Type v

  evenLevel Z u v a = a
  evenLevel (S steps) u v a = oddLevel steps u v a

  oddLevel Z u v a = a
  oddLevel (S steps) u v a = evenLevel steps u v a
