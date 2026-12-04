module DoubleRise

rise : Nat -> Nat
rise Z = Z
rise (S n) = S (rise n)

doubleRise : (n : Nat) -> rise (rise n) = rise n
doubleRise Z = Refl
doubleRise (S n) = cong S (doubleRise n)

%rewrite_checked "doubleRise"
