-- Test various mixfix patterns
import Language.Mixfix

infixr 0 if_then_else_

if_then_else_ : Bool -> Lazy a -> Lazy a -> a
if_then_else_ True t _ = t
if_then_else_ False _ f = f

-- Test 1: Simple if-then-else
result1 : Nat
result1 = if True then 1 else 2

-- Test 2: Nested if-then-else (not supported yet)
result2 : Nat
result2 = if True then (if False then 1 else 2) else 3

-- Test 3: if-then-else with parentheses
result3 : Nat
result3 = if True then 1 + 2 else 3 + 4
