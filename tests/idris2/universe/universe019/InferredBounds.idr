module InferredBounds

first : (u, v : Level) -> (a : Type (lsuc u)) ->
        {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
first u v a = a

second : (v, w : Level) -> (a : Type v) ->
         {auto 0 bound : LevelLTE v w} -> Type w
second v w a = a

export
chain : (u, v, w : Level) -> (a : Type (lsuc u)) -> Type w
chain u v w a =
  let intermediate = first u v a
      result = second v w intermediate
  in result

export
chainCase : (pick : Bool) -> (u, v, w : Level) ->
            (a : Type (lsuc u)) -> Type w
chainCase pick u v w a =
  case pick of
    True => let intermediate = first u v a in second v w intermediate
    False => second v w (first u v a)
