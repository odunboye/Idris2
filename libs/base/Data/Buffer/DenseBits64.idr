module Data.Buffer.DenseBits64

import Data.Buffer
import Data.Fin

%default total

||| A fixed number of contiguous 64-bit words. Indexing uses an element
||| position rather than a byte offset.
export
data DenseBits64 : Nat -> Type where
  MkDenseBits64 : Buffer -> DenseBits64 n

||| An index tied to a particular element count. The runtime position is
||| a machine integer so bulk producers do not build unary Fin values.
export
data DenseIndex : Nat -> Type where
  MkDenseIndex : Int -> DenseIndex n

export %inline
position : DenseIndex n -> Int
position (MkDenseIndex i) = i

||| Convert a Fin using the buffer as evidence that the size fits the ABI.
export %inline
index : DenseBits64 n -> Fin n -> DenseIndex n
index _ i = MkDenseIndex (cast (finToNat i))

%foreign "scheme:blodwen-buffer-getbits64"
         "RefC:idris2_getDenseBits64"
         "node:lambda:(buf,offset)=>buf.readBigUInt64LE(offset)"
prim__get : Buffer -> Int -> PrimIO Bits64

export %inline
read : DenseBits64 n -> DenseIndex n -> IO Bits64
read (MkDenseBits64 storage) (MkDenseIndex i) =
  primIO (prim__get storage (i * 8))

%foreign "scheme:blodwen-buffer-generatebits64"
         "RefC:idris2_generateDenseBits64"
         "node:lambda:(size,f)=>{const b=Buffer.allocUnsafe(size);for(let i=0;i<size;i+=8)b.writeBigUInt64LE(f(BigInt(i/8)),i);return b;}"
prim__generate : Int -> (Int -> Bits64) -> PrimIO Buffer

%foreign "scheme:blodwen-buffer-foldbits64"
         "RefC:idris2_foldDenseBits64"
         "node:lambda:(b,f,acc)=>{for(let i=0;i<b.length;i+=8)acc=f(acc)(b.readBigUInt64LE(i));return acc;}"
prim__fold : Buffer -> (Bits64 -> Bits64 -> Bits64) -> Bits64 -> PrimIO Bits64

%foreign "scheme:blodwen-buffer-quadraticbits64"
         "RefC:idris2_quadraticDenseBits64"
         "node:lambda:(size,seed)=>{const b=Buffer.allocUnsafe(size);for(let i=0;i<size;i+=8){const j=BigInt(i/8);b.writeBigUInt64LE(BigInt.asUintN(64,seed+j*j),i);}return b;}"
prim__quadratic : Int -> Bits64 -> PrimIO Buffer

%foreign "scheme:blodwen-buffer-affinebits64"
         "RefC:idris2_affineDenseBits64"
         "node:lambda:(size,seed,step)=>{const b=Buffer.allocUnsafe(size); for(let i=0;i<size;i+=8){b.writeBigUInt64LE(seed,i); seed=BigInt.asUintN(64,seed+step);} return b;}"
prim__affine : Int -> Bits64 -> Bits64 -> PrimIO Buffer

%foreign "scheme:blodwen-buffer-sumbits64"
         "RefC:idris2_sumDenseBits64"
         "node:lambda:(buf,initial)=>{for(let i=0;i<buf.length;i+=8){initial=BigInt.asUintN(64,initial+buf.readBigUInt64LE(i));} return initial;}"
prim__sum : Buffer -> Bits64 -> PrimIO Bits64

byteCount : Nat -> Maybe Int
byteCount n =
  let words : Integer = cast n in
  if words > 268435455 then Nothing else Just (cast (words * 8))

||| Allocate the exact number of words, with the same initial zero contents
||| as Data.Buffer.newBuffer. The native ABI uses a signed 32-bit byte count.
export
allocate : (n : Nat) -> IO (Maybe (DenseBits64 n))
allocate n = case byteCount n of
  Nothing => pure Nothing
  Just bytes => map (map MkDenseBits64) (newBuffer bytes)

||| Produce words directly into their final buffer, in increasing index
||| order. The destination stays private until every write has completed.
export
generate : (n : Nat) -> (DenseIndex n -> Bits64) -> IO (Maybe (DenseBits64 n))
generate n init = case byteCount n of
  Nothing => pure Nothing
  Just bytes => map (Just . MkDenseBits64) $
    primIO (prim__generate bytes (\i => init (MkDenseIndex i)))

||| Encode a fixed two-word layout directly into its final storage.
export %inline
pair : Bits64 -> Bits64 -> IO (DenseBits64 2)
pair first second =
  map MkDenseBits64 (primIO (prim__affine 16 first (second - first)))

||| Visit every word in increasing index order.
export
foldWords : (n : Nat) -> (Bits64 -> Bits64 -> Bits64) -> Bits64 ->
            DenseBits64 n -> IO Bits64
foldWords _ step initial (MkDenseBits64 storage) =
  primIO (prim__fold storage step initial)

||| Fill directly with seed, seed + step, and so on, modulo 2^64.
export
generateAffine : (n : Nat) -> Bits64 -> Bits64 -> IO (Maybe (DenseBits64 n))
generateAffine n seed step = case byteCount n of
  Nothing => pure Nothing
  Just bytes => map (Just . MkDenseBits64) (primIO (prim__affine bytes seed step))

-- RefC also calls this entry when the ordinary generator callback is
-- proved to be a unit-step progression.
%noinline
generateProgression : (n : Nat) -> Bits64 -> IO (Maybe (DenseBits64 n))
generateProgression n seed = generateAffine n seed 1

-- RefC uses this entry for a verified seed + index^2 callback.
%noinline
generateQuadratic : (n : Nat) -> Bits64 -> IO (Maybe (DenseBits64 n))
generateQuadratic n seed = case byteCount n of
  Nothing => pure Nothing
  Just bytes => map (Just . MkDenseBits64) (primIO (prim__quadratic bytes seed))

||| Sum every word modulo 2^64, starting at the given accumulator.
export %inline
sumWords : Bits64 -> DenseBits64 n -> IO Bits64
sumWords initial (MkDenseBits64 storage) = primIO (prim__sum storage initial)

%transform "dense Bits64 sum" foldWords n (+) initial source = sumWords initial source
