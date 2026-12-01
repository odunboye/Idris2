module Main

import System

%noinline
sumTwice : List Bits64 -> Bits64
sumTwice xs = foldl (+) 0 xs + foldl (+) 1 xs

%noinline
withRetained : List Bits64 -> Bits64
withRetained xs =
  let aggregates = foldl (+) 0 xs + foldl (*) 1 xs in
  aggregates + cast (length xs)

%noinline
dependentFold : List Bits64 -> Bits64
dependentFold xs =
  let first = foldl (+) 0 xs in
  first + foldl (-) first xs

%noinline
subtract : List Bits64 -> Bits64
subtract xs = foldl (-) 17 xs

%noinline
mix : Bits64 -> Bits64 -> Bits64
mix acc item = (acc + item) * 3

%noinline
foldMix : List Bits64 -> Bits64
foldMix xs = foldl mix 0 xs + foldl mix 1 xs

%noinline
withCallback : (Bits64 -> Bits64 -> Bits64) -> List Bits64 -> Bits64
withCallback callback xs = foldl callback 0 xs

main : IO ()
main = do
  [_, first, second, third] <- getArgs | _ => pure ()
  let xs : List Bits64 = [cast first, cast second, cast third]
  printLn (sumTwice xs)
  printLn (withRetained xs)
  printLn (dependentFold xs)
  printLn (subtract xs)
  printLn (foldMix xs)
  printLn (withCallback (\acc, item => acc * cast first + item) xs)
