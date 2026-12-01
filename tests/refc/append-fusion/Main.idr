module Main

import System

%noinline
left : String -> String -> String -> String -> String
left a b c d = ((a ++ b) ++ c) ++ d

%noinline
right : String -> String -> String -> String -> String
right a b c d = a ++ (b ++ (c ++ d))

%noinline
repeatInput : String -> String -> String
repeatInput a b = (a ++ b) ++ a

%noinline
sharedResult : String -> String -> String
sharedResult a b =
  let joined = a ++ b in
  joined ++ joined

main : IO ()
main = do
  [_, a, b, c, d] <- getArgs | _ => pure ()
  putStrLn (left a b c d)
  putStrLn (right a b c d)
  putStrLn (repeatInput a b)
  putStrLn (sharedResult a b)
