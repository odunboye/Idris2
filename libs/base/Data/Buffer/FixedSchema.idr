module Data.Buffer.FixedSchema

import Data.Bits
import Data.Buffer
import Language.Reflection

%default total
%language ElabReflection

public export
data Width = W8 | W16 | W32 | W64

public export
data ByteOrder = Little | Big

public export
record Field where
  constructor MkField
  width : Width
  order : ByteOrder

||| Each unsigned field is passed as a zero-extended Bits64 in schema order.
public export
Consumer : List Field -> Type -> Type
Consumer [] result = result
Consumer (_ :: fields) result = Bits64 -> Consumer fields result

public export
Decoder : List Field -> Type -> Type
Decoder fields result = Buffer -> Int -> result -> Consumer fields result -> IO result

widthBytes : Width -> Nat
widthBytes W8 = 1
widthBytes W16 = 2
widthBytes W32 = 4
widthBytes W64 = 8

sizeOf : List Field -> Nat
sizeOf [] = 0
sizeOf (f :: rest) = widthBytes f.width + sizeOf rest

export %noinline
prim__fits : Buffer -> Int -> Int -> PrimIO Bits8
prim__fits buffer offset width = toPrim $ do
  size <- rawSize buffer
  pure (if offset >= 0 && offset <= size && width >= 0 && width <= size - offset
           then 1 else 0)

-- Preserve the Idris value across the RefC call. The native helper only
-- transfers the fallback or applies the success continuation.
data DecodeResult : Type -> Type where
  Finished : a -> DecodeResult a

readBytes : Nat -> ByteOrder -> Buffer -> Int -> Bits64 -> IO Bits64
readBytes Z _ _ _ acc = pure acc
readBytes (S n) Little buffer offset acc = do
  byte <- getBits8 buffer offset
  -- The caller starts at the most significant byte for little endian.
  readBytes n Little buffer (offset - 1) (shiftL acc 8 .|. cast byte)
readBytes (S n) Big buffer offset acc = do
  byte <- getBits8 buffer offset
  readBytes n Big buffer (offset + 1) (shiftL acc 8 .|. cast byte)

-- Generated code checks the complete span before reading any field.
-- The sign of the width selects the byte order.
export %noinline
unsafeReadField : Buffer -> Int -> Int -> PrimIO Bits64
unsafeReadField buffer offset width world =
  if width < 0
     then toPrim (readBytes (cast (negate width)) Big buffer offset 0) world
     else toPrim (readBytes (cast width) Little buffer (offset + width - 1) 0) world

%noinline
prim__two : {0 a : Type} -> Buffer -> Int ->
            (Bits64 -> Bits64 -> DecodeResult a) ->
            DecodeResult a -> PrimIO (DecodeResult a)
prim__two buffer offset consume fallback = toPrim $ do
  1 <- fromPrim (prim__fits buffer offset 16) | _ => pure fallback
  first <- fromPrim (unsafeReadField buffer offset 8)
  second <- fromPrim (unsafeReadField buffer (offset + 8) 8)
  pure (consume first second)

export %inline
decodeTwoWords : Buffer -> Int -> a -> (Bits64 -> Bits64 -> a) -> IO a
decodeTwoWords buffer offset fallback consume =
  fromPrim (\world => case prim__two buffer offset
                              (\first, second => Finished (consume first second))
                              (Finished fallback) world of
                         MkIORes (Finished result) next => MkIORes result next)

interpretFields : (fields : List Field) ->
                  Buffer -> Int -> Consumer fields result -> IO result
interpretFields [] _ _ consume = pure consume
interpretFields (field :: rest) buffer offset consume = do
  let bytes = widthBytes field.width
  let start = case field.order of
                    Little => offset + cast (pred bytes)
                    Big => offset
  value <- readBytes bytes field.order buffer start 0
  interpretFields rest buffer (offset + cast bytes) (consume value)

||| Decode unsigned fields in schema order, using a byte-by-byte interpreter.
||| The fallback is returned if the offset or extent is outside the buffer.
export
interpret : (fields : List Field) -> Decoder fields result
interpret fields buffer offset fallback consume = do
  size <- rawSize buffer
  let width = cast {to = Integer} (sizeOf fields)
  if offset < 0 || offset > size || width > cast (size - offset)
     then pure fallback
     else interpretFields fields buffer offset consume

number : Nat -> TTImp
number n = IPrimVal EmptyFC (I (cast n))

-- A run of little-endian fields that exactly fills one machine word
-- can share a load. Short runs keep their original field widths.
takeWord : Nat -> List Field -> Maybe (List Field, List Field)
takeWord Z fields = Just ([], fields)
takeWord (S _) [] = Nothing
takeWord remaining@(S _) (field@(MkField width Little) :: fields) =
  let bytes = widthBytes width in
  if bytes <= remaining
     then do
       (group, suffix) <- takeWord (remaining `minus` bytes) fields
       pure (field :: group, suffix)
     else Nothing
takeWord (S _) (_ :: _) = Nothing

unpack : List Field -> Nat -> TTImp -> TTImp -> TTImp
unpack [] _ _ consume = consume
unpack (field :: fields) byte word consume =
  let bytes = widthBytes field.width
      shifted = if byte == 0 then word else `(prim__shr_Bits64 ~(word) (cast ~(number (byte * 8))))
      value = case field.width of
                   W8 => `(prim__and_Bits64 ~(shifted) 255)
                   W16 => `(prim__and_Bits64 ~(shifted) 65535)
                   W32 => `(prim__and_Bits64 ~(shifted) 4294967295)
                   W64 => shifted
  in unpack fields (byte + bytes) word `(~(consume) ~(value))

generate : Nat -> List Field -> Nat -> TTImp -> TTImp -> TTImp -> TTImp -> TTImp
generate Z _ _ _ _ world consume = `(MkIORes ~(consume) ~(world))
generate (S _) [] _ _ _ world consume = `(MkIORes ~(consume) ~(world))
generate (S fuel) input@(MkField width order :: fields) delta buffer base world consume =
  let here = if delta == 0 then base else `(~(base) + ~(number delta))
      at = show delta
      value = IVar EmptyFC (UN $ Basic ("field" ++ at))
      nextWorld = IVar EmptyFC (UN $ Basic ("world" ++ at))
      emit = \bytes, rest =>
        ICase EmptyFC [] `(unsafeReadField ~(buffer) ~(here) ~(bytes) ~(world))
              (Implicit EmptyFC False)
              [PatClause EmptyFC `(MkIORes ~(value) ~(nextWorld)) rest]
  in case takeWord 8 input of
          Just (group, suffix) =>
            emit (number 8)
                 (generate fuel suffix (delta + 8) buffer base nextWorld
                           (unpack group 0 value consume))
          Nothing =>
            let bytes = widthBytes width
                encoded = IPrimVal EmptyFC (I (case order of
                                               Little => cast bytes
                                               Big => negate (cast bytes)))
            in emit encoded (generate fuel fields (delta + bytes) buffer base nextWorld
                                      `(~(consume) ~(value)))

-- The primitive reads both words before invoking the continuation.
twoWords : List Field -> Maybe (List Field, List Field)
twoWords fields = do
  (first, rest) <- takeWord 8 fields
  (second, []) <- takeWord 8 rest | _ => Nothing
  pure (first, second)

generateStraightLine : List Field -> TTImp -> TTImp
generateStraightLine fields consume =
  let body = generate (length fields) fields 0 `(buffer) `(offset) `(next) consume
  in `(fromPrim (\world =>
         case prim__fits buffer offset ~(number (sizeOf fields)) world of
              MkIORes fits next =>
                case fits of
                     0 => MkIORes fallback next
                     _ => ~(body)))

generateDecoder : List Field -> TTImp -> TTImp
generateDecoder fields consume =
  case twoWords fields of
       Just (first, second) =>
         let getFirst = unpack first 0 `(firstWord) consume
             getSecond = unpack second 0 `(secondWord) getFirst
         in `(decodeTwoWords buffer offset fallback (\firstWord, secondWord => ~(getSecond)))
       Nothing => generateStraightLine fields consume

||| Elaborate a straight-line decoder from a statically known fixed-width
||| schema. The generated decoder checks the total extent before any load.
||| Use this with %runElab. For schemas supplied at runtime, use interpret.
export
specialise : {0 result : Type} -> (fields : List Field) -> Elab (Decoder fields result)
specialise fields =
  if sizeOf fields > 2147483647
     then fail "Fixed schema exceeds the supported buffer size"
     else let body = generateDecoder fields `(consume)
           in check `(\buffer, offset, fallback, consume => ~(body))
