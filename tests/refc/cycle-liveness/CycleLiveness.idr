module CycleLiveness

import Data.IORef
import System
import System.Concurrency
import System.FFI

%foreign "C:idris2_getNull,libidris2_support,idris_support.h"
nullPointer : PrimIO AnyPtr

%foreign "C:idris2_collectCycles,libidris2_refc,memoryManagement.h"
collectCycles : PrimIO ()

data Link = End | Next (IORef Link) | Tracked (IORef Link) GCAnyPtr

chain : Nat -> IORef Link -> IO (IORef Link)
chain Z next = pure next
chain (S len) next = do
  node <- newIORef (Next next)
  chain len node

dropRing : IORef Nat -> IO ()
dropRing finalized = do
  root <- newIORef End
  tip <- chain 2048 root
  ptr <- primIO nullPointer
  marker <- onCollectAny ptr (\_ => modifyIORef finalized S)
  writeIORef root (Tracked tip marker)

collectRings : Nat -> IORef Nat -> IO ()
collectRings Z _ = pure ()
collectRings (S count) finalized = do
  dropRing finalized
  primIO collectCycles
  collectRings count finalized

main : IO ()
main = do
  started <- makeSemaphore 0
  release <- makeSemaphore 0
  finalized <- newIORef Z
  parked <- fork $ do
    semaphorePost started
    semaphoreWait release

  semaphoreWait started
  collectRings 8 finalized
  semaphorePost release
  threadWait parked
  primIO collectCycles

  count <- readIORef finalized
  if count == 8
     then putStrLn "deep rings finalized while a worker waited: 8"
     else do putStrLn ("unexpected finalization count " ++ show count)
             exitFailure
