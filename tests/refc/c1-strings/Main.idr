module Main

import Data.List

main : IO ()
main = do
  let controls = "aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0aF0"
  -- Printing forces an actual string literal in generated C, not only chars.
  putStrLn controls
  printLn (map (\c => the Nat (cast c)) (unpack controls) == [127,97,70,48,128,97,70,48,129,97,70,48,130,97,70,48,131,97,70,48,132,97,70,48,133,97,70,48,134,97,70,48,135,97,70,48,136,97,70,48,137,97,70,48,138,97,70,48,139,97,70,48,140,97,70,48,141,97,70,48,142,97,70,48,143,97,70,48,144,97,70,48,145,97,70,48,146,97,70,48,147,97,70,48,148,97,70,48,149,97,70,48,150,97,70,48,151,97,70,48,152,97,70,48,153,97,70,48,154,97,70,48,155,97,70,48,156,97,70,48,157,97,70,48,158,97,70,48,159,97,70,48])
  printLn (length (unpack controls))
