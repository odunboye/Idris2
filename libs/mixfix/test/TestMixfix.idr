infixr 0 if_then_else_
infixr 0 for_in_do_

if_then_else_ : Bool -> Lazy a -> Lazy a -> a
if_then_else_ True t _ = t
if_then_else_ False _ f = f

for_in_do_ : List a -> (a -> b) -> List b
for_in_do_ xs f = map f xs

result : Nat
result = if True then 1 else 2

testFor : List Nat
testFor = for x in [1,2,3] do x * 2
