module Auto

import Data.Buffer.DenseBits64 as Dense
import System

%noinline
progression : (n : Nat) -> Bits64 -> IO (Maybe (DenseBits64 n))
progression n seed = Dense.generate n (\i => seed + cast (Dense.position i))

%noinline
strided : (n : Nat) -> Bits64 -> Bits64 -> IO (Maybe (DenseBits64 n))
strided n seed step = Dense.generate n (\i => seed + cast (Dense.position i) * step)

%noinline
squares : (n : Nat) -> Bits64 -> IO (Maybe (DenseBits64 n))
squares n seed = Dense.generate n (\i =>
  let j : Bits64 = cast (Dense.position i) in seed + j * j)

%noinline
cubes : (n : Nat) -> Bits64 -> IO (Maybe (DenseBits64 n))
cubes n seed = Dense.generate n (\i =>
  let j : Bits64 = cast (Dense.position i) in seed + j * j * j)

%noinline
reduce : (Bits64 -> Bits64 -> Bits64) -> (n : Nat) -> DenseBits64 n -> IO Bits64
reduce step n = Dense.foldWords n step 7

main : IO ()
main = do
  [_, count, raw] <- getArgs | _ => pure ()
  let n : Nat = cast count
  let seed : Bits64 = cast raw
  Just fast <- progression n seed | Nothing => pure ()
  printLn !(Dense.foldWords n (+) 0 fast)
  Just spaced <- strided n seed (seed + 3) | Nothing => pure ()
  printLn !(Dense.foldWords n (+) 0 spaced)
  Just squared <- squares n seed | Nothing => pure ()
  printLn !(Dense.foldWords n (+) 0 squared)
  Just fallback <- cubes n seed | Nothing => pure ()
  printLn !(reduce (\acc, item => acc + item * seed) n fallback)
