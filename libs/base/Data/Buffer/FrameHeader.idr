module Data.Buffer.FrameHeader

import Data.Bits
import Data.Buffer
import Data.Buffer.FixedSchema
import Language.Reflection

%default total
%language ElabReflection

||| A little-endian wire header containing a 16-bit version, 16-bit flags,
||| 32-bit payload size and 64-bit stream identifier, in that order.
public export
record FrameHeader where
  constructor MkFrameHeader
  version : Bits16
  flags : Bits16
  payloadBytes : Bits32
  streamId : Bits64

%foreign "scheme:blodwen-buffer-getbits64le"
         "RefC:idris2_getDenseBits64"
         "node:lambda:(buffer,offset)=>buffer.readBigUInt64LE(offset)"
prim__getWord : Buffer -> Int -> PrimIO Bits64

||| Read the header at the start of the buffer. Following payload bytes are
||| permitted. The two fixed-width loads fit after a single extent check.
export %inline
decode : Buffer -> IO (Maybe FrameHeader)
decode buffer = do
  size <- rawSize buffer
  if size < 16
     then pure Nothing
     else do
       fields <- primIO (prim__getWord buffer 0)
       stream <- primIO (prim__getWord buffer 8)
       pure (Just (MkFrameHeader (cast fields)
                                 (cast (shiftR fields 16))
                                 (cast (shiftR fields 32))
                                 stream))

headerSchema : List Field
headerSchema = [MkField W16 Little, MkField W16 Little,
                MkField W32 Little, MkField W64 Little]

%inline
decodeFields : {0 result : Type} -> Decoder FrameHeader.headerSchema result
decodeFields = %runElab specialise headerSchema

||| Read the header at the start of the buffer and pass its fields to a
||| consumer. A short buffer returns the fallback. Following payload bytes
||| are permitted.
export %inline
decodeWith : Buffer -> result ->
             (Bits16 -> Bits16 -> Bits32 -> Bits64 -> result) -> IO result
decodeWith buffer fallback consume =
  decodeFields buffer 0 fallback
    (\version, flags, payload, stream => consume (cast version) (cast flags) (cast payload) stream)
