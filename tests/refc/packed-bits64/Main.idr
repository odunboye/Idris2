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

main : IO ()
main = do
  raw <- getArgs
  let values : List Bits64 = map cast (drop 1 raw)
  cell <- newIORef values
  traverse_ (putStrLn . classify) values
  shared <- readIORef cell
  printLn $ map (\v => v + 1) shared
