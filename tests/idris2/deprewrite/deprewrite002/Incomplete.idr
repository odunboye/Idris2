module Incomplete

helper : (n : Nat) -> n + 0 = n
helper n = ?missing

incomplete : (n : Nat) -> n + 0 = n
incomplete n = helper n

%rewrite "incomplete"
