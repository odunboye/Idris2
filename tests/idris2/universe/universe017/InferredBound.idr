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

export
forward : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
forward lower upper value = manual lower upper value

unbounded : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
unbounded u v a = Nat

export
stillUnbounded : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
stillUnbounded u v a = unbounded u v a

export
forwardLet : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
forwardLet u v a = let result = manual u v a in result

export
unboundedLet : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
unboundedLet u v a = let result = unbounded u v a in result
