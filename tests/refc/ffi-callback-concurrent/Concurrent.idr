module Concurrent

import Data.List
import System
import System.Concurrency
import System.FFI

%foreign "C:invoke_callback,libcallback_concurrent,callback.h"
invoke : (Int64 -> Int64) -> PrimIO Int64

-- Share the C ABI with invoke while testing the separate Idris IO signature.
%foreign "C:invoke_callback,libcallback_concurrent,callback.h"
invokeIO : (Int64 -> PrimIO Int64) -> PrimIO Int64

%foreign "C:invoke_string,libcallback_concurrent,callback.h"
invokeString : (Int64 -> String) -> PrimIO Int64

%foreign "C:invoke_string_arg,libcallback_concurrent,callback.h"
invokeStringArg : (String -> Int64) -> PrimIO Int64

%foreign "C:invoke_pointer,libcallback_concurrent,callback.h"
invokePointer : (AnyPtr -> AnyPtr) -> PrimIO Int64

exercise : Nat -> Int64 -> IO Bool
exercise Z _ = pure True
exercise (S remaining) offset = do
  result <- primIO (invoke (+ offset))
  if result == 42 + offset
     then exercise remaining offset
     else pure False

worker : Semaphore -> Semaphore -> Int64 -> IO ()
worker ready start offset = do
  semaphorePost ready
  semaphoreWait start
  ok <- exercise 128 offset
  if ok then pure () else exitFailure

joinThreads : List ThreadID -> IO ()
joinThreads [] = pure ()
joinThreads (thread :: remaining) = do
  threadWait thread
  joinThreads remaining

main : IO ()
main = do
  ready <- makeSemaphore 0
  start <- makeSemaphore 0
  threads <- traverse (\offset => fork (worker ready start offset)) [1, 2, 3, 4, 5, 6, 7, 8]
  traverse_ (const (semaphoreWait ready)) threads
  traverse_ (const (semaphorePost start)) threads
  joinThreads threads
  putStrLn "concurrent callbacks: OK"
  ioValue <- primIO (invokeIO (\value => toPrim (pure (value + 8))))
  stringOk <- primIO (invokeString (("callback-" ++) . show))
  stringArgOk <- primIO (invokeStringArg (\input => if input == "input" then 1 else 0))
  pointerOk <- primIO (invokePointer id)
  if ioValue == 50 && stringOk == 1 && stringArgOk == 1 && pointerOk == 1
     then putStrLn "callback values and ownership: OK"
     else exitFailure
