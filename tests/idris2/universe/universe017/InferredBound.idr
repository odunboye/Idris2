module InferredBound

export
widen : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
widen u v a = a
