module InferredLevel

data Wrap : Level -> Type -> Type where
  WrapAt : {l : Level} -> {a : Type l} -> a -> Wrap l a

higher : Wrap (lsuc lzero) Type
higher = WrapAt {a = Type} Nat

failingInferredLevel : Wrap lzero Type
failingInferredLevel = WrapAt {a = Type} Nat
