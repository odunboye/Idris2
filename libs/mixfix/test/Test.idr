||| Test module for mixfix preprocessing
module Test

import Language.Mixfix
import Data.String

-------------------------------------------------------------------------------
-- Test Cases
-------------------------------------------------------------------------------

||| Test mixfix name parsing
testParseName : IO ()
testParseName = do
  putStrLn "\n=== Testing parseMixfixName ==="

  let test1 = parseMixfixName "for_in_do_"
  putStrLn $ "for_in_do_ => " ++ show test1

  let test2 = parseMixfixName "if_then_else_"
  putStrLn $ "if_then_else_ => " ++ show test2

  let test3 = parseMixfixName "_+_"
  putStrLn $ "_+_ => " ++ show test3

  let test4 = parseMixfixName "_*_"
  putStrLn $ "_*_ => " ++ show test4

||| Test operator creation
testCreate : IO ()
testCreate = do
  putStrLn "\n=== Testing mkMixfix ==="

  let op1 = mkMixfix "for_in_do_"
  putStrLn $ show op1

  let op2 = mkMixfix "if_then_else_"
  putStrLn $ show op2

||| Test declaration scanning
testScan : IO ()
testScan = do
  putStrLn "\n=== Testing scanMixfixDecls ==="

  let source1 = unlines
        [ "infixr 0 for_in_do_"
        , ""
        , "for_in_do_ : List a -> (a -> b) -> List b"
        , "for_in_do_ xs f = map f xs"
        ]
  putStrLn $ "Source:\n" ++ source1
  putStrLn $ "Found:\n" ++ debugMixfix source1

  let source2 = unlines
        [ "infixr 0 if_then_else_"
        , "infixl 6 _+_"
        , "infixr 5 _*_"
        , ""
        , "stuff"
        ]
  putStrLn $ "\nSource:\n" ++ source2
  putStrLn $ "Found:\n" ++ debugMixfix source2

||| Test full preprocessing
testPreprocess : IO ()
testPreprocess = do
  putStrLn "\n=== Testing preprocess ==="

  let source = unlines
        [ "infixr 0 if_then_else_"
        , ""
        , "if_then_else_ : Bool -> Lazy a -> Lazy a -> a"
        , "if_then_else_ True t _ = t"
        , "if_then_else_ False _ f = f"
        , ""
        , "result : Nat"
        , "result = if True then 1 else 2"
        ]

  putStrLn $ "Input:\n" ++ source
  putStrLn $ "\nOutput:\n" ++ preprocess source

||| Run all tests
main : IO ()
main = do
  testParseName
  testCreate
  testScan
  testPreprocess

  putStrLn "\n=== All tests complete ==="
