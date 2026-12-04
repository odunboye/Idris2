module Main
import Data.List

-- Recursive Int loops using div/mod on negative values: these are planned as
-- scalar workers, so they exercise idris2_scalar_{div,mod}_i64 directly.
f : Int -> Int -> Int -> Int
f 0 _ acc = acc
f n d acc = f (n - 1) d (acc * 31 + ((n - 50) `mod` d) * 7 + ((n - 50) `div` d))

-- Tight loop with a literal modulus: the shape that used to stay boxed.
loop : Int -> Int -> Int -> Int
loop i n acc = if i >= n then acc else loop (i + 1) n ((acc + i * i) `mod` 1000003)

g : Int8 -> Int8 -> Int8
g a b = a `mod` b + a `div` b

h : Int -> Int -> (Int, Int)
h a b = (a `div` b, a `mod` b)

main : IO ()
main = do
  for_ [1, 2, 3, 7, -1, -2, -3, -7, 100] $ \d => printLn (f 100 d 0)
  for_ [(-4,2),(-6,3),(-5,3),(5,-3),(-5,-3),(-7,-7),(-128,-1),(127,-128)] $ \(a, b) => printLn (g a b)
  for_ [(-4,2),(-9223372036854775808,3),(-9223372036854775807,9223372036854775807),(9223372036854775807,-9223372036854775808),(-9223372036854775808,-9223372036854775808),(0,-5)] $ \(a, b) => printLn (h a b)
  printLn (loop 0 1000000 0)
