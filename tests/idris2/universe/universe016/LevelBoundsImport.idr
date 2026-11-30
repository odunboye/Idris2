module LevelBoundsImport

import LevelBounds

useBound : ((u, v : Level) -> (a : Type (lsuc u)) ->
            (0 bound : LevelLTE (lsuc u) v) -> Type v) -> Type 1
useBound f = f lzero (lsuc lzero) (Type 0) (LevelLTESucc LevelLTEZero)

good : Type 1
good = useBound widen

goodAuto : Type 1
goodAuto = widenAuto lzero (lsuc lzero) (Type 0)
