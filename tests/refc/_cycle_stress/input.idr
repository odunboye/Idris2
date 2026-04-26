-- Multi-threaded cycle-collector stress test for the RefC backend.
--
-- Main builds a shared list of 500 self-referential IORef cycles tagged
-- 1..500 before any worker runs.  Sixteen workers then concurrently walk
-- the shared list, reading each element's tag and accumulating (tag + 1)
-- into a per-thread IORef.  The per-thread totals are folded into a
-- shared IORef under a mutex at the tail of each worker; the worker hot
-- path (readIORef on a cyclic object -> transient incRef/decRef ->
-- possibleCycleRoot -> cc_roots_push, potentially firing
-- idris2_collectCycles at the CC_ROOTS_THRESHOLD of 256) runs without
-- any Idris-level synchronisation across all 16 threads.
--
-- Per thread the sum is  sum_{n=1..500} (n + 1)  =  125750
-- Across 16 threads that is  16 * 125750  =  2012000.
--
-- The shared cycles are kept live by the list held in main, so no
-- cycle is actually freed during the concurrent phase; the test
-- exercises cc_roots buffering + COLOUR/BUFFERED header bit flips
-- concurrently, which is what step-3's cc_mutex must serialise.
-- Mismatch totals or crashes indicate a regression in
-- support/refc/memoryManagement.c.

module Main

import Data.IORef
import System.Concurrency

data Tree : Type where
    Leaf : Tree
    Node : IORef Tree -> IORef Tree -> Int -> Tree

-- Build a single self-referential cycle tagged `n` and return its IORef.
mkCycle : Int -> IO (IORef Tree)
mkCycle n = do
    ref <- newIORef Leaf
    writeIORef ref (Node ref ref n)
    pure ref

-- Build `count..1` cycles; returns the list in descending-tag order.
mkCycles : Int -> IO (List (IORef Tree))
mkCycles 0 = pure []
mkCycles n = do
    r  <- mkCycle n
    rs <- mkCycles (n - 1)
    pure (r :: rs)

-- Worker: walk the shared list once, summing (tag + 1) into localAcc,
-- then fold localAcc into the shared total under `totalM`.
walk : List (IORef Tree) -> IORef Int -> IO ()
walk [] _ = pure ()
walk (r :: rs) acc = do
    tree <- readIORef r
    case tree of
         Leaf => walk rs acc
         Node _ _ t => do
             cur <- readIORef acc
             writeIORef acc (cur + t + 1)
             walk rs acc

worker : List (IORef Tree) -> Mutex -> IORef Int -> IO ()
worker shared totalM totalRef = do
    localAcc <- newIORef 0
    walk shared localAcc
    local <- readIORef localAcc
    mutexAcquire totalM
    n <- readIORef totalRef
    writeIORef totalRef (n + local)
    mutexRelease totalM

forkN : Int -> List (IORef Tree) -> Mutex -> IORef Int -> IO (List ThreadID)
forkN 0 _ _ _ = pure []
forkN k shared m r = do
    tid  <- fork (worker shared m r)
    rest <- forkN (k - 1) shared m r
    pure (tid :: rest)

joinAll : List ThreadID -> IO ()
joinAll [] = pure ()
joinAll (t :: ts) = do
    threadWait t
    joinAll ts

main : IO ()
main = do
    shared   <- mkCycles 500
    totalM   <- makeMutex
    totalRef <- newIORef 0
    tids     <- forkN 16 shared totalM totalRef
    joinAll tids
    got <- readIORef totalRef
    putStrLn ("got      = " ++ show got)
    putStrLn ("expected = 2012000")
    if got == 2012000
       then putStrLn "PASS"
       else putStrLn "FAIL"
