module BenchFold

-- Tail-recursive list builder (accumulator avoids deep stack)
makeList : Nat -> List Nat -> List Nat
makeList 0 acc = acc
makeList (S n) acc = makeList n (S n :: acc)

sumList : List Nat -> Nat -> Nat
sumList [] acc = acc
sumList (x :: xs) acc = sumList xs (acc + x)

main : IO ()
main = do
    let xs = makeList 200000 []
    printLn (sumList xs 0)
