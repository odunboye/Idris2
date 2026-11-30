module ForeignThread

import System.FFI

%foreign "C:invoke_on_foreign_thread,libcallback_concurrent,callback.h"
invoke : (Int64 -> Int64) -> PrimIO Int64

main : IO ()
main = do
  result <- primIO (invoke (+ 1))
  putStrLn (show result)
