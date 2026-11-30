module RuleB
import public Steps

dropFall : (n : Nat) -> rise (fall n) = rise n
dropFall n = cong rise (fallId n)

%rewrite_checked "dropFall"
