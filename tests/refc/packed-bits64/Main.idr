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

singleton : Bits64 -> List Bits64
singleton value = [value]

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
    _ :: value :: _ => printLn (singleton (cast value))
    _ => pure ()
