module RecursiveLevelsImport

import RecursiveLevels

direct : Type 1
direct = repeatLevel 2 lzero (lsuc lzero) (Type 0)

group : Type 1
group = evenLevel 3 lzero (lsuc lzero) (Type 0)
