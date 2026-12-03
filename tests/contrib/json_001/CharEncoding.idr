import Language.JSON

import Data.List
import Data.String

main : IO ()
main = do
  printLn $ filter (not . roundTrips) chars
  case parse "\"\\ud83d\\ude00\\u006b\"" of
    Just (JString text) => printLn (unpack text == [chr 128512, 'k'])
    _ => printLn False
  case parse "\"\\ud83d\"" of
    Nothing => printLn True
    _ => printLn False
  where chars : List Int
        chars = [0 .. 55295]

        roundTrips : Int -> Bool
        roundTrips n =
          let s = singleton $ chr n
              v = JString s
           in case parse (show v) of
                   Just (JString x) => x == s
                   _                => False

