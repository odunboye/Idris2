module Main

import Data.IORef
import Data.String
import System.Concurrency

writeFrames : Nat -> IORef String -> IO ()
writeFrames Z _ = pure ()
writeFrames (S n) shared = do
    writeIORef shared ("value:" ++ show n)
    writeFrames n shared

readFrames : Nat -> IORef String -> IORef Nat -> IO ()
readFrames Z _ _ = pure ()
readFrames (S n) shared errors = do
    frame <- readIORef shared
    -- Force a read of the heap-backed string while the writer replaces it.
    if isPrefixOf "value:" frame && length frame >= 7 && length frame <= 11
       then pure ()
       else modifyIORef errors (+ 1)
    readFrames n shared errors

main : IO ()
main = do
    shared <- newIORef "value:0"
    errors <- newIORef Z
    reader <- fork (readFrames 20000 shared errors)
    writer <- fork (writeFrames 10000 shared)
    threadWait writer
    threadWait reader
    failures <- readIORef errors
    if failures == Z
       then putStrLn "shared IORef payloads: OK"
       else putStrLn $ "invalid frames: " ++ show failures
