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

%noinline
prim__get : Buffer -> Int -> PrimIO Bits64
prim__get storage offset world = toPrim (getBits64 storage offset) world

export %inline
read : DenseBits64 n -> DenseIndex n -> IO Bits64
read (MkDenseBits64 storage) (MkDenseIndex i) =
  primIO (prim__get storage (i * 8))

fillWords : Nat -> Buffer -> Int -> (Int -> Bits64) -> IO ()
fillWords Z _ _ _ = pure ()
fillWords (S n) storage i produce = do
  setBits64 storage (i * 8) (produce i)
  fillWords n storage (i + 1) produce

readWords : Nat -> Buffer -> Int -> (Bits64 -> Bits64 -> Bits64) -> Bits64 -> IO Bits64
readWords Z _ _ _ acc = pure acc
readWords (S n) storage offset step acc = do
  value <- fromPrim (prim__get storage offset)
  readWords n storage (offset + 8) step (step acc value)

%noinline
prim__generate : Int -> (Int -> Bits64) -> PrimIO Buffer
prim__generate bytes produce = toPrim $ do
  Just storage <- newBuffer bytes | Nothing => assert_total (idris_crash "dense buffer allocation failed")
  fillWords (cast (bytes `div` 8)) storage 0 produce
  pure storage

%noinline
prim__fold : Buffer -> (Bits64 -> Bits64 -> Bits64) -> Bits64 -> PrimIO Bits64
prim__fold storage step initial = toPrim $ do
  bytes <- rawSize storage
  readWords (cast (bytes `div` 8)) storage 0 step initial

%noinline
prim__quadratic : Int -> Bits64 -> PrimIO Buffer
prim__quadratic bytes seed world = prim__generate bytes (\i =>
  let j : Bits64 = cast i in seed + j * j) world

%noinline
prim__affine : Int -> Bits64 -> Bits64 -> PrimIO Buffer
prim__affine bytes seed step world = prim__generate bytes (\i => seed + cast i * step) world

%noinline
prim__sum : Buffer -> Bits64 -> PrimIO Bits64
prim__sum storage initial world = prim__fold storage (+) initial world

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
