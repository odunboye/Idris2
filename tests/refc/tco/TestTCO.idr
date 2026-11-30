module TestTCO

-- Tail-call optimisation stress tests for the RefC backend.
--
-- These cases exercise direct loops, the trampoline, and construction:
--   1. Direct self-recursion (the common case)
--   2. Mutually recursive functions (A → B → A → …)
--   3. Continuation-passing style (higher-order tail calls via closures)
--   4. A function with >16 arguments (FUNStar / vararglist path)
--   5. A direct loop that swaps and shares owned arguments
--   6. Recursion directly under a constructor
--
-- The depth tests exceed the capacity of the C stack.

-- 1. Direct tail-recursion ------------------------------------------------

countDown : Int -> Int
countDown 0 = 0
countDown n = countDown (n - 1)

-- 2. Mutual tail-recursion -------------------------------------------------
-- isEven/isOdd bounce between two functions.  A naive implementation would
-- grow the stack by one frame per step; with the trampoline each "bounce"
-- is O(1) stack.

mutual
  isEven : Int -> Bool
  isEven 0 = True
  isEven n = isOdd (n - 1)

  isOdd : Int -> Bool
  isOdd 0 = False
  isOdd n = isEven (n - 1)

-- 3. CPS (higher-order tail calls through closures) -----------------------
-- The trampoline must also handle AApp in tail position via
-- idris2_tailcall_apply_closure.

cpsCounting : Int -> (Int -> Int) -> Int
cpsCounting 0 k = k 0
cpsCounting n k = cpsCounting (n - 1) k

-- 4. >16-argument function (FUNStar dispatch path) -------------------------
-- This function takes 17 parameters; the RefC codegen emits it with the
-- `Value *var_arglist[17]` signature and dispatches it through FUNStar.
-- Tail-recursive so we can verify the FUNStar path is stack-safe.

loop17 : Int ->              -- countdown
         Int -> Int -> Int ->    -- a b c
         Int -> Int -> Int ->    -- d e f
         Int -> Int -> Int ->    -- g h i
         Int -> Int -> Int ->    -- j k l
         Int -> Int -> Int ->    -- m n o
         Int ->                  -- p  (17th arg)
         Int
loop17 0 a b c d e f g h i j k l m n o p = a + b + c + d + e + f +
                                             g + h + i + j + k + l +
                                             m + n + o + p
loop17 cnt a b c d e f g h i j k l m n o p =
  loop17 (cnt - 1) a b c d e f g h i j k l m n o p

rotate : Int -> String -> String -> String -> String
rotate 0 a b c = a ++ ":" ++ b ++ ":" ++ c
rotate 1 a b c = rotate 0 c a c
rotate n a b c = rotate (n - 1) b c a

items : Nat -> Bits64 -> List Bits64
items Z x = []
items (S n) x = x :: items n (x + 1)

sumItems : List Bits64 -> Bits64 -> Bits64
sumItems [] acc = acc
sumItems (x :: xs) acc = sumItems xs (acc + x)

-- A non-self tail call at the end must resolve before storing the last field.
data Chain = End String | Link Chain String

finish : String -> Chain
finish label = End label

chain : Nat -> String -> Chain
chain Z label = finish (label ++ "!")
chain (S n) label = Link (chain n label) label

describeChain : Chain -> String
describeChain (Link (Link (End last) inner) outer) = outer ++ ":" ++ inner ++ ":" ++ last
describeChain _ = "unexpected chain"

-- Main --------------------------------------------------------------------

main : IO ()
main = do
  -- 1. Direct self-recursion: 1 000 000 steps
  let r1 = countDown 1000000
  putStrLn $ "countDown 1000000 = " ++ show r1

  -- 2. Mutual recursion: 1 000 000 steps
  let r2 = isEven 1000000
  putStrLn $ "isEven 1000000 = " ++ show r2

  -- 3. CPS: 1 000 000 steps
  let r3 = cpsCounting 1000000 id
  putStrLn $ "cpsCounting 1000000 = " ++ show r3

  -- 4. >16 args / FUNStar path: 1 000 000 steps
  let r4 = loop17 1000000 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
  putStrLn $ "loop17 1000000 = " ++ show r4

  putStrLn $ rotate 3 ("a" ++ show r1) ("b" ++ show r2) ("c" ++ show r3)
  printLn $ sumItems (items 200000 1) 0
  putStrLn $ describeChain (chain 2 ("label" ++ show r4))
