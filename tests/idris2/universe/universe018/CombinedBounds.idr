module CombinedBounds

export
combine : (u, v, w : Level) -> (a : Type (lsuc u)) ->
          (0 first : LevelLTE (lsuc u) v) ->
          (0 second : LevelLTE v w) -> Type w
combine u v w a first second = a

export
raise : (u, v : Level) -> (a : Type (lsuc u)) ->
        (0 bound : LevelLTE u v) -> Type (lsuc v)
raise u v a bound = a

export
joinBelow : (u, v, w : Level) -> (a : Type (lmax u v)) ->
            (0 left : LevelLTE u w) -> (0 right : LevelLTE v w) -> Type w
joinBelow u v w a left right = a

export
intoJoin : (u, v, w : Level) -> (a : Type u) ->
           (0 bound : LevelLTE u v) -> Type (lmax v w)
intoJoin u v w a bound = a

export
bridge : (u, v, w : Level) -> (a : Type (lsuc u)) ->
         (0 first : LevelLTE (lsuc u) v) ->
         (0 second : LevelLTE (lsuc v) w) -> Type w
bridge u v w a first second = a

-- The successor rule supplies a step in the middle of the proof.
export
middleLift : (u, v, w : Level) -> (a : Type (lsuc u)) ->
             (0 first : LevelLTE u v) ->
             (0 second : LevelLTE (lsuc v) w) -> Type w
middleLift u v w a first second = a
