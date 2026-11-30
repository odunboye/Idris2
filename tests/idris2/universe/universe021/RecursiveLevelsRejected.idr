module RecursiveLevelsRejected

stronger : (steps : Nat) -> (u, v : Level) -> (a : Type (lsuc u)) ->
           {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
stronger Z u v a = a
stronger (S steps) u v a = stronger steps (lsuc u) v a

missingAnnotation : (steps : Nat) -> (u, v : Level) -> (a : Type (lsuc u)) ->
                    Type v
missingAnnotation Z u v a = a
missingAnnotation (S steps) u v a = missingAnnotation steps u v a
