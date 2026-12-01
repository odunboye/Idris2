module Main

import System

%noinline
repeatAppend : Bits64 -> String -> String -> String
repeatAppend n piece acc =
  if n == 0 then acc else repeatAppend (n - 1) piece (acc ++ piece)

%noinline
repeatPrepend : Bits64 -> String -> String -> String
repeatPrepend n piece acc =
  if n == 0 then acc else repeatPrepend (n - 1) piece (piece ++ acc)

main : IO ()
main = do
  [_, raw, piece, seed] <- getArgs | _ => pure ()
  let n : Bits64 = cast raw
  putStrLn (repeatAppend n piece seed)
  putStrLn (repeatAppend n "" seed)
  putStrLn (repeatAppend 0 piece seed)
  putStrLn (repeatAppend n piece piece)
  putStrLn (repeatPrepend n piece seed)
