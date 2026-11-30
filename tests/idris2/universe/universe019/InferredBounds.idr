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

export
chainClauses : (pick : Bool) -> (u, v, w : Level) ->
               (a : Type (lsuc u)) -> Type w
chainClauses True low middle high item = first low high item
chainClauses False bottom center top value =
  let checked = first bottom center value
  in Nat

export
directCase : (pick : Bool) -> (u, v : Level) -> (a : Type u) -> Type v
directCase pick low high value =
  if pick then value else value

twoAtOnce : (u, v, w : Level) -> (a : Type (lsuc u)) ->
            {auto 0 first : LevelLTE (lsuc u) v} ->
            {auto 0 second : LevelLTE v w} -> Type w
twoAtOnce u v w a = a

export
forwardBoth : (u, v, w : Level) -> (a : Type (lsuc u)) -> Type w
forwardBoth u v w a = twoAtOnce u v w a

raisedMax : (u, v, w : Level) -> (a : Type (lmax u v)) ->
            {auto 0 bound : LevelLTE (lmax u v) w} -> Type w
raisedMax u v w a = a

export
forwardMax : (u, v, w : Level) -> (a : Type (lmax u v)) -> Type w
forwardMax u v w a = raisedMax u v w a
