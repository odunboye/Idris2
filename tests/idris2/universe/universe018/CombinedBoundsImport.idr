module CombinedBoundsImport

import CombinedBounds

good : Type 2
good = combine lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)
               (LevelLTESucc LevelLTEZero) (LevelLTESucc LevelLTEZero)

raised : Type 2
raised = raise lzero (lsuc lzero) (Type 0) LevelLTEZero

joined : Type 2
joined = joinBelow lzero (lsuc lzero) (lsuc (lsuc lzero)) (Type 0)
                   LevelLTEZero (LevelLTESucc LevelLTEZero)
