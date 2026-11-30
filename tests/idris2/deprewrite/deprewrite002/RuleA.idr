module RuleA
import public Steps

dropRise : (n : Nat) -> rise (fall n) = fall n
dropRise n = riseId (fall n)

%rewrite_checked "dropRise"
