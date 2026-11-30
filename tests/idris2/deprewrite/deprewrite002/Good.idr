module Good
import Steps

%rewrite_checked "riseId"

works : (n : Nat) -> rise n = n
works n = Refl
