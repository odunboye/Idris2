module CombinedBounds

export
combine : (u, v, w : Level) -> (a : Type (lsuc u)) ->
          (0 first : LevelLTE (lsuc u) v) ->
          (0 second : LevelLTE v w) -> Type w
combine u v w a first second = a
