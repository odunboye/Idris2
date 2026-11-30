module LevelBoundsRejected

import LevelBounds

bad : Type 0
bad = widen lzero lzero (Type 0) LevelLTEZero

escape : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
escape = widen

namespace Shadow
  data LevelLTE : Level -> Level -> Type where
    Bogus : LevelLTE lower upper

  forged : (u, v : Level) -> (a : Type (lsuc u)) ->
           {0 bound : Shadow.LevelLTE (lsuc u) v} -> Type v
  forged u v a {bound} = a

levelEquality : (u, v : Level) ->
                (0 bound : LevelLTE (lsuc u) v) -> Type (lsuc u) = Type v
levelEquality u v bound = Refl

badAuto : Type 0
badAuto = widenAuto lzero lzero (Type 0)
