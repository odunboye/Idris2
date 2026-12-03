module Cyclic

f : Nat -> Nat
f Z = Z
f (S n) = S (f n)

g : Nat -> Nat
g Z = Z
g (S n) = S (g n)

forward : (n : Nat) -> f n = g n
forward Z = Refl
forward (S n) = cong S (forward n)

backward : (n : Nat) -> g n = f n
backward n = sym (forward n)

%rewrite "forward"
%rewrite "backward"

unequal : (n : Nat) -> f n = n + 1
unequal n = Refl
