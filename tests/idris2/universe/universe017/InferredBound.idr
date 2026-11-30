module InferredBound

export
widen : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
widen u v a = a

export
widenBy : (pick : Bool) -> (u, v : Level) -> (a : Type (lsuc u)) -> Type v
widenBy True lower upper value = value
widenBy False left right item = item

export
manual : (u, v : Level) -> (a : Type (lsuc u)) ->
         {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
manual lower upper value = value
