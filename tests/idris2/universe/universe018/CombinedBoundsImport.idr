module CombinedBoundsImport

import CombinedBounds

good : Type 2
good = combine lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)
               (LevelLTESucc LevelLTEZero) (LevelLTESucc LevelLTEZero)
