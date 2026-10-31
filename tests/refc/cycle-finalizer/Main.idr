module Main

import Data.IORef
import Data.Maybe
import System.Concurrency

%foreign "C:idris2_getNull,libidris2_support,idris_support.h"
nullPointer : PrimIO AnyPtr

%foreign "C:idris2_collectCycles,libidris2_refc,memoryManagement.h"
collectCycles : PrimIO ()

-- anchor -> managed pointer -> finalizer closure -> anchor.
makeCycle : IORef Nat -> IO ()
makeCycle count = do
    anchor <- newIORef (the (Maybe GCAnyPtr) Nothing)
    ptr <- primIO nullPointer
    managed <- onCollectAny ptr (\_ => do
        value <- readIORef anchor
        case value of
            Nothing => modifyIORef count (+ 100)
            Just _ => modifyIORef count (+ 1))
    writeIORef anchor (Just managed)

-- A finalizer may publish a candidate back into a live object. Its callback
-- must run once, but reclamation must wait until that new owner releases it.
makeResurrectingCycle : IORef Nat -> IORef (Maybe GCAnyPtr) -> IO ()
makeResurrectingCycle count keeper = do
    anchor <- newIORef (the (Maybe GCAnyPtr) Nothing)
    ptr <- primIO nullPointer
    managed <- onCollectAny ptr (\_ => do
        value <- readIORef anchor
        writeIORef keeper value
        modifyIORef count (+ 1))
    writeIORef anchor (Just managed)

-- Two managed pointers share one finalizer closure and one captured graph.
-- Each callback must see the complete graph, even after the first callback.
makeSharedCycle : IORef Nat -> IO ()
makeSharedCycle count = do
    anchor <- newIORef (the (List GCAnyPtr) [])
    ptr <- primIO nullPointer
    let finalize : AnyPtr -> IO () = \_ => do
          values <- readIORef anchor
          modifyIORef count (+ length values)
    first <- onCollectAny ptr finalize
    second <- onCollectAny ptr finalize
    writeIORef anchor [first, second]

-- Running callbacks while all other mutators are parked would deadlock here.
makeJoiningCycle : IORef Nat -> IO ()
makeJoiningCycle count = do
    anchor <- newIORef (the (Maybe GCAnyPtr) Nothing)
    ptr <- primIO nullPointer
    managed <- onCollectAny ptr (\_ => do
        value <- readIORef anchor
        case value of
            Nothing => modifyIORef count (+ 100)
            Just _ => do
                worker <- fork (modifyIORef count (+ 1))
                threadWait worker)
    writeIORef anchor (Just managed)

main : IO ()
main = do
    count <- newIORef Z
    makeCycle count
    primIO collectCycles
    first <- readIORef count
    putStrLn $ "finalized: " ++ show first
    primIO collectCycles
    second <- readIORef count
    putStrLn $ "after second collection: " ++ show second

    resurrected <- newIORef Z
    keeper <- newIORef (the (Maybe GCAnyPtr) Nothing)
    makeResurrectingCycle resurrected keeper
    primIO collectCycles
    value <- readIORef keeper
    putStrLn $ "resurrected: " ++ show (isJust value)
    primIO collectCycles
    writeIORef keeper Nothing
    primIO collectCycles
    runs <- readIORef resurrected
    putStrLn $ "after release: " ++ show runs

    shared <- newIORef Z
    makeSharedCycle shared
    primIO collectCycles
    visits <- readIORef shared
    putStrLn $ "shared graph visits: " ++ show visits
    primIO collectCycles
    again <- readIORef shared
    putStrLn $ "after shared collection: " ++ show again

    joined <- newIORef Z
    makeJoiningCycle joined
    primIO collectCycles
    completed <- readIORef joined
    putStrLn $ "joined finalizer: " ++ show completed
