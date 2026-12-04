module CheckedNat

import Data.Nat
import Data.Vect
import Syntax.PreorderReasoning

%rewrite_checked "plusZeroRightNeutral"

coerceLength : Vect (n + 0) Nat -> Vect n Nat
coerceLength xs = xs
