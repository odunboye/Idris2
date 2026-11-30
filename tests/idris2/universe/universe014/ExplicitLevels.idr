module ExplicitLevels

atLevel : {l : Level} -> (a : Type l) -> a -> a
atLevel a x = x

atMax : (l, r : Level) -> (a : Type (lmax l r)) -> a -> a
atMax l r a x = x

small : Nat
small = atLevel {l = lzero} Nat 0

large : Type
large = atLevel {l = lsuc lzero} Type Nat

inferred : Type
inferred = atLevel Type Nat

maximum : Type
maximum = atMax lzero (lsuc lzero) Type Nat

failingLevel : Type
failingLevel = atLevel {l = lzero} Type Nat
