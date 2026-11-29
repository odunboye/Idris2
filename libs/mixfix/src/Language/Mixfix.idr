||| Agda-style mixfix operators for Idris 2
module Language.Mixfix

import Data.String
import Data.List

%default total

-------------------------------------------------------------------------------
-- Core Types
-------------------------------------------------------------------------------

public export
data MixfixPart = Kw String | Hole

export
Eq MixfixPart where
  Kw s1 == Kw s2 = s1 == s2
  Hole == Hole = True
  _ == _ = False

export
Show MixfixPart where
  show (Kw s) = "Kw(" ++ s ++ ")"
  show Hole = "Hole"

export covering
parseMixfixName : String -> List MixfixPart
parseMixfixName name = loop name []
  where
    loop : String -> List MixfixPart -> List MixfixPart
    loop input acc =
      case unpack input of
        [] => reverse acc
        ('_' :: rest) => loop (pack rest) (Hole :: acc)
        cs =>
          let (kwChars, rest) = span (/= '_') cs
          in if null kwChars
               then loop (pack rest) acc
               else loop (pack rest) (Kw (pack kwChars) :: acc)

public export
record MixfixOperator where
  constructor MkMixfix
  name : String
  parts : List MixfixPart
  keywords : List String
  arity : Nat

export covering
mkMixfix : String -> MixfixOperator
mkMixfix name =
  let parts = parseMixfixName name
      keywords = mapMaybe (\case Kw s => Just s; Hole => Nothing) parts
      arity = length (filter (== Hole) parts)
  in MkMixfix name parts keywords arity

export
Show MixfixOperator where
  show op = op.name ++ " (arity " ++ show op.arity ++ "): " ++ show op.parts

-------------------------------------------------------------------------------
-- Declaration Extraction
-------------------------------------------------------------------------------

isFixityDecl : String -> Bool
isFixityDecl line =
  case words (trim line) of
    ("infixl" :: _) => True
    ("infixr" :: _) => True
    ("infix" :: _) => True
    _ => False

getOperatorName : String -> Maybe String
getOperatorName line =
  case words (trim line) of
    [fixty, prec, name] => Just name
    [fixty, name] => Just name
    _ => Nothing

isMixfixName : String -> Bool
isMixfixName name =
  case unpack name of
    [] => False
    (_ :: rest) => case reverse rest of
      [] => False
      (_ :: init) => any (== '_') init

export covering
scanMixfixDecls : String -> List MixfixOperator
scanMixfixDecls src =
  let lineList = lines src
      fixityLines = filter isFixityDecl lineList
      opNames = mapMaybe getOperatorName fixityLines
      mixfixNames = filter isMixfixName opNames
  in map mkFix mixfixNames
  where
    mkFix : String -> MixfixOperator
    mkFix n = mkMixfix n

-------------------------------------------------------------------------------
-- Transformation
-------------------------------------------------------------------------------

firstJust : (a -> Maybe b) -> List a -> Maybe b
firstJust f [] = Nothing
firstJust f (x :: xs) = case f x of
  Just y => Just y
  Nothing => firstJust f xs

collectUntilKw : List String -> List String -> (List String, List String)
collectUntilKw kws ws = go ws []
  where
    go : List String -> List String -> (List String, List String)
    go [] acc = (reverse acc, [])
    go (w :: rest) acc =
      if elem w kws
        then (reverse acc, w :: rest)
        else go rest (w :: acc)

matchMixfixWords : List MixfixPart -> List String -> List String -> Maybe (List String)
matchMixfixWords [] _ args = Just (reverse args)
matchMixfixWords _ [] _ = Nothing
matchMixfixWords (Kw kw :: restParts) (w :: restWords) args =
  if w == kw
    then matchMixfixWords restParts restWords args
    else Nothing
matchMixfixWords (Hole :: restParts) (w :: restWords) args =
  let nextKws = mapMaybe (\case Kw s => Just s; Hole => Nothing) restParts
      (argWords, remaining) = collectUntilKw nextKws (w :: restWords)
  in matchMixfixWords restParts remaining (unwords argWords :: args)

isFirstKw : String -> MixfixOperator -> Bool
isFirstKw w op = case op.keywords of
  (kw :: _) => w == kw
  [] => False

tryMatchOp : List String -> MixfixOperator -> Maybe (MixfixOperator, List String, List String)
tryMatchOp [] op = Nothing
tryMatchOp (w :: rest) op = case matchMixfixWords op.parts (w :: rest) [] of
  Just args => Just (op, args, [])
  Nothing => Nothing

||| Result of finding a mixfix pattern
public export
record MixfixMatch where
  constructor MkMatch
  before : List String
  op : MixfixOperator
  args : List String
  after : List String

searchFromPos : List MixfixOperator -> List String -> List String -> Maybe MixfixMatch
searchFromPos ops pref ws = case ws of
  [] => Nothing
  (w :: rest) =>
    case firstJust (tryMatchOp (w :: rest)) (filter (isFirstKw w) ops) of
      Just (op, args, suffix) => Just (MkMatch (reverse pref) op args suffix)
      Nothing => searchFromPos ops (w :: pref) rest

findMixfixPattern : List MixfixOperator -> List String -> Maybe MixfixMatch
findMixfixPattern ops ws = searchFromPos ops [] ws

transformSingleLine : List MixfixOperator -> String -> String
transformSingleLine ops line =
  let wordsList = words line
  in case findMixfixPattern ops wordsList of
       Nothing => line
       Just result =>
         let m = result
             before = if null m.before then "" else unwords m.before ++ " "
             after = if null m.after then "" else " " ++ unwords m.after
             call = m.op.name ++ " " ++ concat (intersperse " " m.args)
         in before ++ call ++ after

export covering
preprocess : String -> String
preprocess src =
  let ops = scanMixfixDecls src
  in if null ops
       then src
       else unlines (map (transformSingleLine ops) (lines src))

-------------------------------------------------------------------------------
-- Debug
-------------------------------------------------------------------------------

export covering
debugMixfix : String -> String
debugMixfix src =
  let ops = scanMixfixDecls src
  in if null ops
       then "No mixfix operators found"
       else concat (intersperse "\n" (map show ops))

export covering
testParse : String -> String
testParse name = show (parseMixfixName name)
