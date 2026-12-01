module Main

import System

%noinline
sumTwice : List Bits64 -> Bits64
sumTwice xs = foldl (+) 0 xs + foldl (+) 1 xs

%noinline
subtract : List Bits64 -> Bits64
subtract xs = foldl (-) 17 xs

%noinline
withCallback : (Bits64 -> Bits64 -> Bits64) -> List Bits64 -> Bits64
withCallback callback xs = foldl callback 0 xs

main : IO ()
main = do
  [_, first, second, third] <- getArgs | _ => pure ()
  let xs : List Bits64 = [cast first, cast second, cast third]
  printLn (sumTwice xs)
  printLn (subtract xs)
  printLn (withCallback (\acc, item => acc * cast first + item) xs)
