module Main

import Data.Buffer.DenseBits64 as Dense
import Data.Fin
import System

main : IO ()
main = do
  [_, raw, oversize] <- getArgs | _ => pure ()
  let seed : Bits64 = cast raw
  Just buffer <- Dense.generate 3 (\i => seed + cast (Dense.position i))
    | Nothing => putStrLn "rejected"
  printLn !(Dense.read buffer (Dense.index buffer FZ))
  printLn !(Dense.read buffer (Dense.index buffer (FS (FS FZ))))
  printLn !(Dense.foldWords 3 (+) 0 buffer)
  fixed <- Dense.pair seed (seed + 3)
  printLn !(Dense.read fixed (Dense.index fixed (FS FZ)))
  Just blank <- Dense.allocate 1 | Nothing => putStrLn "rejected"
  printLn !(Dense.read blank (Dense.index blank FZ))
  Just _ <- Dense.generate 0 (\_ => 0) | Nothing => putStrLn "rejected"
  case !(Dense.allocate (cast oversize)) of
    Nothing => putStrLn "oversize rejected"
    Just _ => putStrLn "oversize accepted"
