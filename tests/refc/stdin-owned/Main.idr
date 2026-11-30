module Main

main : IO ()
main = do
  first <- getLine
  empty <- getLine
  unicode <- getLine
  eof <- getLine
  putStrLn first
  putStrLn empty
  putStrLn unicode
  putStrLn ("eof=" ++ eof)
