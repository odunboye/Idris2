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

%foreign "scheme:blodwen-buffer-setbits64"
         "RefC:idris2_setDenseBits64"
         "node:lambda:(buf,offset,value)=>buf.writeBigUInt64LE(value, offset)"
prim__set : Buffer -> Int -> Bits64 -> PrimIO ()

export %inline
read : DenseBits64 n -> DenseIndex n -> IO Bits64
read (MkDenseBits64 storage) (MkDenseIndex i) =
  primIO (prim__get storage (i * 8))

%inline
write : DenseBits64 n -> DenseIndex n -> Bits64 -> IO ()
write (MkDenseBits64 storage) (MkDenseIndex i) value =
  primIO (prim__set storage (i * 8) value)

%foreign "scheme:blodwen-new-buffer"
         "RefC:idris2_newDenseBits64"
         "node:lambda:size=>Buffer.alloc(size)"
prim__allocateUninitialized : Int -> PrimIO Buffer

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
  Just bytes => do
    storage <- primIO (prim__allocateUninitialized bytes)
    let destination = MkDenseBits64 storage
    fill destination n 0
    pure (Just destination)
  where
    fill : DenseBits64 n -> Nat -> Int -> IO ()
    fill destination Z offset = pure ()
    fill destination (S remaining) offset = do
      let i = MkDenseIndex offset
      write destination i (init i)
      fill destination remaining (offset + 1)

||| Encode a fixed two-word layout directly into its final storage.
export %inline
pair : Bits64 -> Bits64 -> IO (DenseBits64 2)
pair first second =
  map MkDenseBits64 (primIO (prim__affine 16 first (second - first)))

||| Visit every word in increasing index order.
export
foldWords : (n : Nat) -> (Bits64 -> Bits64 -> Bits64) -> Bits64 ->
            DenseBits64 n -> IO Bits64
foldWords n step initial source = go n 0 initial
  where
    go : Nat -> Int -> Bits64 -> IO Bits64
    go Z offset acc = pure acc
    go (S remaining) offset acc = do
      value <- read source (MkDenseIndex offset)
      go remaining (offset + 1) (step acc value)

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

||| Sum every word modulo 2^64, starting at the given accumulator.
export %inline
sumWords : Bits64 -> DenseBits64 n -> IO Bits64
sumWords initial (MkDenseBits64 storage) = primIO (prim__sum storage initial)

%transform "dense Bits64 sum" foldWords n (+) initial source = sumWords initial source
