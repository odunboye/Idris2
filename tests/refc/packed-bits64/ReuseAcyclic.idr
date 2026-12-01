module ReuseAcyclic

import Data.IORef

data Cell : Type where
  MkCell : Int -> Maybe (IORef (Maybe Cell)) -> Cell

%foreign "C:inspect_reused_cell,acyclic_probe.h"
inspect : Cell -> PrimIO Bits64

%noinline
makeCell : Int -> Cell
makeCell value = MkCell value Nothing

%noinline
attach : Cell -> IORef (Maybe Cell) -> Cell
attach (MkCell value _) ref = MkCell value (Just ref)

main : IO ()
main = do
  ref <- newIORef Nothing
  let cell = makeCell 17
  before <- primIO (inspect cell)
  let updated = attach cell ref
  after <- primIO (inspect updated)
  -- The low bit records certification and the remaining bits identify
  -- the allocation. Check that the same allocation lost certification.
  printLn (before == after + 1)
