module Main

import Data.Vect

-- concrete endpoints: the compiler must be able to evaluate these during type checking
p1 : [the Int 1 .. 3] = [1, 2, 3]
p1 = Refl

p2 : [the Int 3 .. 1] = [3, 2, 1]
p2 = Refl

p3 : [the Int 4 .. 4] = [4]
p3 = Refl

p4 : [the Integer 1 .. 3] = [1, 2, 3]
p4 = Refl

p5 : [the Integer 3 .. 1] = [3, 2, 1]
p5 = Refl

p6 : [the Int8 (-2) .. 1] = [-2, -1, 0, 1]
p6 = Refl

-- the list length is computed at the type level
v1 : Vect (length [the Int 1 .. 4]) Int
v1 = [1, 2, 3, 4]

v2 : Vect (length [the Integer 5 .. 2]) Integer
v2 = [5, 4, 3, 2]

-- Nat has its own instance and must be untouched
p7 : [the Nat 1 .. 3] = [1, 2, 3]
p7 = Refl


minI : Int
minI = -9223372036854775807 - 1

maxI : Int
maxI = 9223372036854775807

main : IO ()
main = do
  printLn [1 .. the Int 5]
  printLn [the Int 5 .. 1]
  printLn [the Int 3 .. 3]
  printLn [the Int 0 .. 0]
  printLn [the Int (-3) .. 3]
  printLn [the Int 3 .. (-3)]
  printLn [maxI - 3 .. maxI]
  printLn [maxI .. maxI - 3]
  printLn [minI .. minI + 3]
  printLn [minI + 3 .. minI]
  printLn [minI .. minI]
  printLn [maxI .. maxI]
  printLn (length [the Int 1 .. 100000], sum [the Int 1 .. 100000])
  printLn (length [the Int 100000 .. 1], sum [the Int 100000 .. 1])
  printLn [the Int8 (-128) .. (-125)]
  printLn [the Int8 127 .. 124]
  printLn [the Int16 (-3) .. 3]
  printLn [the Int32 5 .. 2]
  printLn [the Int64 1 .. 4]
  printLn [the Integer (-2) .. 3]
  printLn [the Integer 3 .. (-2)]
  printLn [the Integer 5 .. 5]
  printLn [the Nat 2 .. 6]
  printLn [the Nat 6 .. 2]
