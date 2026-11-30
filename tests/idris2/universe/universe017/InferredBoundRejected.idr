module InferredBoundRejected

import InferredBound

bad : Type 0
bad = widen lzero lzero (Type 0)

escape : (u, v : Level) -> (a : Type (lsuc u)) -> Type v
escape = widen

badCycle : (u : Level) -> (a : Type (lsuc u)) -> Type u
badCycle u a = a

branchBad : Type 0
branchBad = widenBy False lzero lzero (Type 0)
