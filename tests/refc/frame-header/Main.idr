module Main

import Data.Buffer
import Data.Buffer.FrameHeader
import Data.Buffer.FixedSchema
import Language.Reflection

%language ElabReflection

putBytes : Buffer -> Int -> List Bits8 -> IO ()
putBytes buffer offset [] = pure ()
putBytes buffer offset (byte :: rest) = do
  setBits8 buffer offset byte
  putBytes buffer (offset + 1) rest

%noinline
retainHeader : Buffer -> IO (Maybe FrameHeader)
retainHeader buffer = decode buffer

testHeader : IO ()
testHeader = do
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
  Just decoded <- retainHeader wire | Nothing => putStrLn "rejected"
  printLn decoded.version
  printLn decoded.flags
  printLn decoded.payloadBytes
  printLn decoded.streamId
mixedSchema : List Field
mixedSchema = [MkField W8 Big, MkField W16 Little, MkField W32 Big, MkField W64 Big]

mixed : Decoder Main.mixedSchema (List Bits64)
mixed = %runElab specialise mixedSchema

packedSchema : List Field
packedSchema = [MkField W32 Little, MkField W32 Little, MkField W64 Little]

packed : Decoder Main.packedSchema (List Bits64)
packed = %runElab specialise packedSchema

empty : Decoder [] Bits64
empty = %runElab specialise []

collectMixed : Bits64 -> Bits64 -> Bits64 -> Bits64 -> List Bits64
collectMixed a b c d = [a, b, c, d]

collectPacked : Bits64 -> Bits64 -> Bits64 -> List Bits64
collectPacked a b c = [a, b, c]

testTruncation : List Int -> IO Bool
testTruncation [] = pure True
testTruncation (size :: rest) = do
  Just small <- newBuffer size | Nothing => pure False
  Nothing <- decode small | Just _ => pure False
  testTruncation rest

%noinline
frameChecksum : Buffer -> Bits64 -> IO Bits64
frameChecksum buffer initial =
  decodeWith buffer initial
    (\v, f, p, s => initial + cast v + cast f + cast p + s)

%noinline
checksumLoop : Bits64 -> Buffer -> Bits64 -> IO Bits64
checksumLoop n buffer initial =
  if n == 0 then pure initial else do
    next <- decodeWith buffer initial
      (\v, f, p, s => initial + cast v + cast f + cast p + s)
    checksumLoop (n - 1) buffer next

%inline
packedSum : Decoder Main.packedSchema Bits64
packedSum = %runElab specialise packedSchema

%noinline
packedLoop : Bits64 -> Buffer -> Int -> Bits64 -> IO Bits64
packedLoop n buffer offset initial =
  if n == 0 then pure initial else do
    next <- packedSum buffer offset initial (\a, b, c => initial + a + b + c)
    packedLoop (n - 1) buffer (offset + 1) next

%noinline
checksumRecord : Buffer -> Bits64 -> IO Bits64
checksumRecord buffer initial = do
  Just header <- decode buffer | Nothing => pure initial
  pure (initial + cast header.version + cast header.flags +
        cast header.payloadBytes + header.streamId)

testSchema : IO ()
testSchema = do
  printLn !(testTruncation [0..15])
  Just buffer <- newBuffer 17 | Nothing => putStrLn "allocation failed"
  putBytes buffer 1
    [52, 18, 205, 171, 152, 186, 220, 254,
     239, 205, 171, 137, 103, 69, 35, 129]
  fast <- mixed buffer 1 [] collectMixed
  slow <- interpret mixedSchema buffer 1 [] collectMixed
  printLn fast
  printLn (fast == slow)
  fastPacked <- packed buffer 1 [] collectPacked
  slowPacked <- interpret packedSchema buffer 1 [] collectPacked
  printLn (fastPacked == slowPacked)
  printLn !(packed buffer 2 [] collectPacked)
  printLn !(packed buffer (-1) [] collectPacked)
  printLn !(mixed buffer 9223372036854775807 [] collectMixed)
  printLn !(empty buffer 17 0 99)
  printLn !(empty buffer 18 0 99)
  Just exact <- newBuffer 16 | Nothing => putStrLn "allocation failed"
  putBytes exact 0 [255, 255, 255, 255, 255, 255, 255, 255,
                    255, 255, 255, 255, 255, 255, 255, 255]
  printLn !(decodeWith exact False
      (\v, f, p, s => v == 65535 && f == 65535 && p == 4294967295 &&
                       s == 18446744073709551615))
  printLn !(decodeWith buffer False (\_, _, _, _ => True))
  let seed : Bits64 = 18446744073709551615
  printLn !(frameChecksum exact seed)
  printLn (!(frameChecksum exact seed) == !(checksumRecord exact seed))
  printLn !(frameChecksum buffer seed)
  Just short <- newBuffer 15 | Nothing => putStrLn "allocation failed"
  printLn !(frameChecksum short seed)
  printLn (!(frameChecksum short seed) == !(checksumRecord short seed))
  printLn !(checksumLoop 0 exact seed)
  printLn !(checksumLoop 3 exact seed)
  printLn !(checksumLoop 3 short seed)
  printLn !(checksumLoop 1 exact seed)
  printLn !(packedLoop 3 buffer 1 seed)

main : IO ()
main = testHeader >> testSchema
