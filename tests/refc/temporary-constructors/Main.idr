module Main

import System

record Pair64 where
  constructor MkPair64
  first64 : Bits64
  second64 : Bits64

record PairText where
  constructor MkPairText
  firstText : String
  secondText : String

direct : Bits64 -> Bits64 -> Bits64
direct x y =
  let p = MkPair64 (x + 1) (y + 2) in
  case p of
    MkPair64 a b => a + b

joinText : String -> String -> String
joinText x y =
  let p = MkPairText (x ++ "!") (y ++ "?") in
  case p of
    MkPairText a b => a ++ b

duplicate : String -> String
duplicate x =
  let p = MkPairText x x in
  case p of
    MkPairText a b => b ++ a

escape : String -> String -> PairText
escape x y = MkPairText x y

unusedField : String -> String -> String
unusedField x y =
  let p = MkPairText (x ++ "!") (y ++ "?") in
  case p of
    MkPairText a _ => a

printPair : PairText -> IO ()
printPair (MkPairText a b) = putStrLn (a ++ ":" ++ b)

main : IO ()
main = do
  [_, x, y] <- getArgs | _ => pure ()
  printLn $ direct (cast x) (cast y)
  putStrLn $ joinText x y
  putStrLn $ duplicate x
  printPair (escape x y)
  putStrLn $ unusedField x y
