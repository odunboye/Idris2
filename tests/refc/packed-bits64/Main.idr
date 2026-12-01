module Main

import Data.IORef
import Data.List
import System

classify : Bits64 -> String
classify 1 = "one"
classify 4294967297 = "bit 32 plus one"
classify 4611686018427387903 = "tag limit"
classify 4611686018427387904 = "first boxed"
classify 18446744073709551615 = "maximum"
classify _ = "other"

singletonBits : Bits64 -> List Bits64
singletonBits value = [value]

sumBits : List Bits64 -> Bits64 -> Bits64
sumBits [] acc = acc
sumBits (value :: rest) acc = sumBits rest (acc + value)

subtractBits : Bits64 -> List Bits64 -> Bits64
subtractBits acc [] = acc
subtractBits acc (value :: rest) = subtractBits (acc - value) rest

buildBits : Bits64 -> Bits64 -> List Bits64 -> List Bits64
buildBits n seed acc =
  if n == 0 then acc else buildBits (n - 1) (seed + 1) (seed :: acc)

hashBits : List Bits64 -> Bits64 -> Bits64
hashBits [] acc = acc
hashBits (value :: rest) acc = hashBits rest (acc * 3 + value)

runFused : Bits64 -> Bits64 -> Bits64 -> Bits64
runFused count seed acc = hashBits (buildBits count seed []) acc

runLiteral : Bits64 -> Bits64 -> Bits64
runLiteral count seed = hashBits (buildBits count seed []) 0

runSumLiteral : Bits64 -> Bits64 -> Bits64
runSumLiteral count seed = sumBits (buildBits count seed []) 0

runTwice : Bits64 -> Bits64 -> Bits64
runTwice count seed =
  let xs = buildBits count seed [] in
  hashBits xs 0 + sumBits xs 0

runEscape : Bits64 -> Bits64 -> List Bits64
runEscape count seed = buildBits count seed []

runLength : Bits64 -> Bits64 -> Nat
runLength count seed = length (buildBits count seed [])

-- Exercise polymorphic list consumers on a node built by a monomorphic
-- producer. The input comes from argv so elaboration cannot fold the value.
main : IO ()
main = do
  raw <- getArgs
  let values : List Bits64 = map cast (drop 1 raw)
  cell <- newIORef values
  traverse_ (putStrLn . classify) values
  shared <- readIORef cell
  printLn $ map (\v => v + 1) shared
  case raw of
    _ :: value :: _ => do
      let mixed = singletonBits (cast value) ++ shared
      printLn $ singletonBits (cast value)
      printLn $ sumBits mixed 0
      printLn $ subtractBits 0 mixed
      printLn mixed
      printLn $ buildBits (cast value + 1) 18446744073709551615 shared
      printLn shared
      printLn $ runFused (cast value + 2) 18446744073709551615 7
      printLn $ runFused 0 18446744073709551615 7
      let count : Bits64 = cast value + 2
      printLn $ runLiteral count 18446744073709551615
      printLn $ runLiteral 0 18446744073709551615
      printLn $ runSumLiteral count 18446744073709551615
      printLn $ runTwice count 18446744073709551615
      printLn $ runEscape count 18446744073709551615
      printLn $ runLength count 18446744073709551615
    _ => pure ()
