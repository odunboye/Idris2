module LevelScope

valid : (u : Level) -> Type (lsuc u)
valid u = Type u

wrongBinder : (n : Nat) -> Type n
wrongBinder n = Nat

unbound : Type noSuchLevel
unbound = Nat
