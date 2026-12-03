module Partial

partial
looping : (n : Nat) -> n + 0 = n
looping n = looping n

%rewrite "looping"
