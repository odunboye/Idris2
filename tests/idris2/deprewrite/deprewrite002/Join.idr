module Join
import Steps

dropRise : (n : Nat) -> rise (fall n) = fall n
dropRise n = riseId (fall n)

dropFall : (n : Nat) -> rise (fall n) = rise n
dropFall n = cong rise (fallId n)

-- The two branches from rise (fall n) reduce to n through these rules.
%rewrite_checked "riseId"
%rewrite_checked "fallId"
%rewrite_checked "dropRise"
%rewrite_checked "dropFall"

works : (n : Nat) -> rise (fall n) = n
works n = Refl
