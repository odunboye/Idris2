module Main
import Language.Mixfix
import System
import System.File

partial
main : IO ()
main = do
  args <- getArgs
  case args of
    [_, "--debug", input] => do
      Right contents <- readFile input
        | Left err => putStrLn $ "Error: " ++ show err
      putStrLn (debugMixfix contents)
    [_, input, output] => do
      Right contents <- readFile input
        | Left err => putStrLn $ "Error reading " ++ input ++ ": " ++ show err
      let processed = preprocess contents
      Right () <- writeFile output processed
        | Left err => putStrLn $ "Error writing " ++ output ++ ": " ++ show err
      pure ()
    _ => putStrLn "Usage: mixfix-preprocess <input.idr> <output.idr>\n       mixfix-preprocess --debug <input.idr>"
