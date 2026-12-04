module Main
import Data.List
pairs : List (Integer, Integer)
pairs = [(-4,2),(-6,3),(-5,3),(5,-3),(-5,-3),(7,3),(7,-3),(-7,-7),(0,5),(-1,5),(-8,4),(100,-10),(-100,10),(-127,127)]
line : Show a => Integral a => a -> a -> String
line a b = show a ++ " " ++ show b ++ " mod=" ++ show (a `mod` b) ++ " div=" ++ show (a `div` b)
main : IO ()
main = do
  for_ pairs $ \(a, b) => putStrLn (line (the Int (fromInteger a)) (fromInteger b))
  for_ pairs $ \(a, b) => putStrLn (line (the Int8 (fromInteger a)) (fromInteger b))
  for_ pairs $ \(a, b) => putStrLn (line (the Int16 (fromInteger a)) (fromInteger b))
  for_ pairs $ \(a, b) => putStrLn (line (the Int32 (fromInteger a)) (fromInteger b))
  putStrLn (line (the Int (-9223372036854775808)) 3)
  putStrLn (line (the Int (-9223372036854775807)) 9223372036854775807)
