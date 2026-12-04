module Increases
import Steps

grow : (n : Nat) -> rise n = rise (rise n)
grow n = sym (riseId (rise n))

%rewrite_checked "grow"
