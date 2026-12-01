module Main

import System

spin : Bits64 -> Bits64 -> Bits64
spin n acc = if n == 0 then acc else spin (n - 1) (acc * 1664525 + 1013904223)

fib : Int -> Int
fib 0 = 0
fib 1 = 1
fib n = fib (n - 1) + fib (n - 2)

wrap : Int64 -> Int64 -> Int64
wrap a b = a + b

%noinline
step : Bits64 -> Bits64 -> Bits64
step a b = a + b + 3

%noinline
forwardStep : Bits64 -> Bits64 -> Bits64
forwardStep a b = step a b

loop : Bits64 -> Bits64 -> Bits64 -> Bits64
loop n acc stepSize =
  if n == 0
    then acc
    else loop (n - 1) (forwardStep acc stepSize) (stepSize + 1)

data OddEq = MkOddEq Bits64

Eq OddEq where
  (MkOddEq a) == (MkOddEq b) = a /= b

main : IO ()
main = do
  [_, input] <- getArgs | _ => pure ()
  let bits : Bits64 = cast input
  printLn $ spin bits 1
  printLn $ loop bits 18446744073709551614 1
  printLn $ fib (cast input)
  printLn $ wrap 9223372036854775807 (cast input)
  printLn $ MkOddEq bits == MkOddEq bits
