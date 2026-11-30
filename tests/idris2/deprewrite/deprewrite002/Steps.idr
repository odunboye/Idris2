module Steps

public export
rise : Nat -> Nat
rise Z = Z
rise (S n) = S (rise n)

public export
fall : Nat -> Nat
fall Z = Z
fall (S n) = S (fall n)

export
riseId : (n : Nat) -> rise n = n
riseId Z = Refl
riseId (S n) = cong S (riseId n)

export
fallId : (n : Nat) -> fall n = n
fallId Z = Refl
fallId (S n) = cong S (fallId n)
