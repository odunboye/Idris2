module Main

import Data.IORef
import System

%foreign "C:idris2_getNull,libidris2_support,idris_support.h"
nullPointer : PrimIO AnyPtr

-- Tail recursion isolates the stack used by disposal from construction.
buildList : Nat -> List Bits64 -> List Bits64
buildList Z tail = tail
buildList (S n) tail = buildList n (cast (S n) :: tail)

sumFrom : Bits64 -> List Bits64 -> Bits64
sumFrom acc [] = acc
sumFrom acc (x :: xs) = sumFrom (acc + x) xs

sumShared : List Bits64 -> Bits64
sumShared xs = sumFrom 0 xs + sum xs

sumSharedGeneric : List Bits64 -> Bits64
sumSharedGeneric xs = foldl (+) 0 xs + foldl (+) 1 xs

first : List Bits64 -> Bits64
first [] = 0
first (x :: _) = x

managed : IORef String -> String -> IO GCAnyPtr
managed order label = do
  ptr <- primIO nullPointer
  onCollectAny ptr (\_ => modifyIORef order (++ label))

discard : List GCAnyPtr -> Bool
discard [] = False
discard (_ :: _) = True

finalizerOrder : IO String
finalizerOrder = do
  order <- newIORef ""
  a <- managed order "A"
  b <- managed order "B"
  c <- managed order "C"
  if discard [a, b, c]
    then readIORef order
    else pure "empty"

main : IO ()
main = do
  [_, size] <- getArgs | _ => pure ()
  let n : Nat = cast size
  printLn $ first (buildList n [])
  let shared = buildList 3 [999]
  printLn $ first (buildList n shared)
  printLn $ sum shared
  putStrLn !finalizerOrder
  printLn $ sumShared (buildList 50000 [])
  printLn $ sumSharedGeneric (buildList 50000 [])
