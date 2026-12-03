module Rollback

data Tagged : Nat -> Nat -> Type where
  Tag : Tagged tag index

consume : (tag : Nat) -> {k : Nat} -> Tagged tag (S k) -> Nat
consume tag Tag = tag

-- Matching f m against g tag postpones a constraint. Keep g tag unchanged
-- and solve k by matching against the index inside S instead.
useRewrite : {n, m : Nat} -> (f, g : Nat -> Nat) -> (tag : Nat) ->
             (prf : n = f m) -> Tagged (g tag) (S n) -> Nat
useRewrite f g tag prf value = consume (g tag) (rewrite prf in value)
