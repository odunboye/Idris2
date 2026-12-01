module Main

import Data.IORef
import System

record PairText where
  constructor MkPairText
  first : String
  second : String

%noinline
consume : PairText -> String
consume (MkPairText first second) = second ++ ":" ++ first

%noinline
direct : String -> String -> String
direct a b = consume (MkPairText (a ++ "!") (b ++ "?"))

%noinline
sharedField : String -> String
sharedField a = consume (MkPairText a a)

%noinline
firstOnly : PairText -> String
firstOnly (MkPairText first _) = first

%noinline
unusedField : String -> String -> String
unusedField a b = firstOnly (MkPairText a b)

%noinline
sharedRecord : String -> String -> String
sharedRecord a b =
  let pair = MkPairText a b
   in consume pair ++ "/" ++ firstOnly pair

record Handles where
  constructor MkHandles
  left : GCAnyPtr
  right : GCAnyPtr

%foreign "C:idris2_getNull,libidris2_support,idris_support.h"
nullPointer : PrimIO AnyPtr

%foreign "C:field_probe_use,field_probe.h"
useHandles : GCAnyPtr -> GCAnyPtr -> Int64

%noinline
consumeHandles : Handles -> Int64
consumeHandles (MkHandles left right) = useHandles left right

%noinline
directHandles : GCAnyPtr -> GCAnyPtr -> Int64
directHandles a b = consumeHandles (MkHandles a b)

managed : IORef String -> String -> IO GCAnyPtr
managed order label = do
  ptr <- primIO nullPointer
  onCollectAny ptr (\_ => modifyIORef order (++ label))

main : IO ()
main = do
  [_, a, b] <- getArgs | _ => pure ()
  putStrLn $ direct a b
  putStrLn $ sharedField a
  putStrLn $ unusedField a b
  putStrLn $ sharedRecord a b
  order <- newIORef ""
  first <- managed order "A"
  second <- managed order "B"
  printLn $ directHandles first second
  putStrLn !(readIORef order)
