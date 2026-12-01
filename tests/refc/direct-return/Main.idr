module Main

import System

data Box = MkBox String String

%noinline
box : String -> Box
box value = MkBox value "!"

%noinline
forwardBox : String -> Box
forwardBox value = box value

%noinline
unbox : Box -> String
unbox (MkBox value suffix) = value ++ suffix

%noinline
render : String -> String
render value = unbox (box value) ++ "/" ++ unbox (forwardBox value)

main : IO ()
main = do
  [_, value] <- getArgs | _ => pure ()
  putStrLn (render value)
