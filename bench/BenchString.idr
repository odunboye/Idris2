module BenchString

-- Use concat on a list to avoid quadratic ++ and deep recursion
-- Exercises String allocation and removeReference
makeStrings : Nat -> List String -> List String
makeStrings 0 acc = acc
makeStrings (S n) acc = makeStrings n ("hello " :: acc)

main : IO ()
main = do
    let ss = makeStrings 200000 []
    let result = concat ss
    printLn (length result)
