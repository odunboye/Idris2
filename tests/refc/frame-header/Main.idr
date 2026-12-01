module Main

import Data.Buffer
import Data.Buffer.FrameHeader

main : IO ()
main = do
  Just short <- newBuffer 15 | Nothing => pure ()
  case !(decode short) of
    Nothing => putStrLn "truncated"
    Just _ => putStrLn "unexpected header"
  Just wire <- newBuffer 17 | Nothing => pure ()
  -- Write explicit bytes so byte order is tested independently of the decoder.
  let bytes : List Bits8 =
        [52, 18, 205, 171, 152, 186, 220, 254,
         239, 205, 171, 137, 103, 69, 35, 129]
  putBytes wire 0 bytes
  Just decoded <- decode wire | Nothing => putStrLn "rejected"
  printLn decoded.version
  printLn decoded.flags
  printLn decoded.payloadBytes
  printLn decoded.streamId
  where
    putBytes : Buffer -> Int -> List Bits8 -> IO ()
    putBytes buffer offset [] = pure ()
    putBytes buffer offset (byte :: rest) = do
      setBits8 buffer offset byte
      putBytes buffer (offset + 1) rest
