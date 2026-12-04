module Compiler.RefC.RefC

import Compiler.RefC.CC

import Compiler.Common
import Compiler.CompileExpr
import Compiler.ANF
import Compiler.Generated

import Core.Directory

import Idris.Syntax

import Libraries.Data.DList
import Data.SortedSet
import Data.SortedMap
import Data.Vect
import Data.List

import System
import System.File

import Data.String
import Idris.Env

import Protocol.Hex
import Libraries.Utils.Path

%default covering


showcCleanStringChar : Char -> String -> String
showcCleanStringChar ' ' = ("_" ++)
showcCleanStringChar '!' = ("_bang" ++)
showcCleanStringChar '"' = ("_quotation" ++)
showcCleanStringChar '#' = ("_number" ++)
showcCleanStringChar '$' = ("_dollar" ++)
showcCleanStringChar '%' = ("_percent" ++)
showcCleanStringChar '&' = ("_and" ++)
showcCleanStringChar '\'' = ("_tick" ++)
showcCleanStringChar '(' = ("_parenOpen" ++)
showcCleanStringChar ')' = ("_parenClose" ++)
showcCleanStringChar '*' = ("_star" ++)
showcCleanStringChar '+' = ("_plus" ++)
showcCleanStringChar ',' = ("_comma" ++)
showcCleanStringChar '-' = ("__" ++)
showcCleanStringChar '.' = ("_dot" ++)
showcCleanStringChar '/' = ("_slash" ++)
showcCleanStringChar ':' = ("_colon" ++)
showcCleanStringChar ';' = ("_semicolon" ++)
showcCleanStringChar '<' = ("_lt" ++)
showcCleanStringChar '=' = ("_eq" ++)
showcCleanStringChar '>' = ("_gt" ++)
showcCleanStringChar '?' = ("_question" ++)
showcCleanStringChar '@' = ("_at" ++)
showcCleanStringChar '[' = ("_bracketOpen" ++)
showcCleanStringChar '\\' = ("_backslash" ++)
showcCleanStringChar ']' = ("_bracketClose" ++)
showcCleanStringChar '^' = ("_hat" ++)
showcCleanStringChar '_' = ("_" ++)
showcCleanStringChar '`' = ("_backquote" ++)
showcCleanStringChar '{' = ("_braceOpen" ++)
showcCleanStringChar '|' = ("_or" ++)
showcCleanStringChar '}' = ("_braceClose" ++)
showcCleanStringChar '~' = ("_tilde" ++)
showcCleanStringChar c
   = if c < chr 32 || c > chr 126
        then (("u" ++ leftPad '0' 4 (asHex (cast c))) ++)
        else strCons c

showcCleanString : List Char -> String -> String
showcCleanString [] = id
showcCleanString (c ::cs) = (showcCleanStringChar c) . showcCleanString cs

cCleanString : String -> String
cCleanString cs = showcCleanString (unpack cs) ""

export
cUserName : UserName -> String
cUserName (Basic n) = cCleanString n
cUserName (Field n) = "rec__" ++ cCleanString n
cUserName Underscore = cCleanString "_"

export
cName : Name -> String
cName (NS ns n) = cCleanString (showNSWithSep "_" ns) ++ "_" ++ cName n
cName (UN n) = cUserName n
cName (MN n i) = cCleanString n ++ "_" ++ cCleanString (show i)
cName (PV n d) = "pat__" ++ cName n
cName (DN _ n) = cName n
cName (Nested i n) = "n__" ++ cCleanString (show i) ++ "_" ++ cName n
cName (CaseBlock x y) = "case__" ++ cCleanString (show x) ++ "_" ++ cCleanString (show y)
cName (WithBlock x y) = "with__" ++ cCleanString (show x) ++ "_" ++ cCleanString (show y)
cName (Resolved i) = "fn__" ++ cCleanString (show i)

escapeChar : Char -> String
escapeChar c = if isAlphaNum c || isNL c
                  then show c
                  else "UINT32_C(" ++ show (ord c) ++ ")"

cStringQuoted : String -> String
cStringQuoted cs = strCons '"' (showCString (unpack cs) "\"")
where
    showCChar : Char -> String -> String
    showCChar '\\' = ("\\\\" ++)
    showCChar c
       = if c < chr 32
            then (("\\x" ++ leftPad '0' 2 (asHex (cast c))) ++ "\"\"" ++)
            else if c < chr 127 then strCons c
            -- C forbids universal character names below U+00A0. DEL is one
            -- UTF-8 byte; C1 controls are C2 followed by the codepoint byte.
            -- Close the literal to prevent following hex digits being absorbed.
            else if c == chr 127 then ("\\x7f\"\"" ++)
            else if c < chr 160 then (("\\xc2\\x" ++ leftPad '0' 2 (asHex (cast c))) ++ "\"\"" ++)
            else if c < chr 65536 then (("\\u" ++ leftPad '0' 4 (asHex (cast c))) ++ "\"\"" ++)
            else (("\\U" ++ leftPad '0' 8 (asHex (cast c))) ++ "\"\"" ++)

    showCString : List Char -> String -> String
    showCString [] = id
    showCString ('"'::cs) = ("\\\"" ++) . showCString cs
    showCString (c ::cs) = (showCChar c) . showCString cs

-- deals with C not allowing `-9223372036854775808` as a literal
showIntMin : Int -> String
showIntMin x = if x == -9223372036854775808
    then "INT64_MIN"
    else "INT64_C("++ show x ++")"

showInt64Min : Int64 -> String
showInt64Min x = if x == -9223372036854775808
    then "INT64_MIN"
    else "INT64_C("++ show x ++")"

cPrimType : PrimType -> String
-- Idris2 specifies Int as "at least the platform native word width, minimum
-- 64-bit".  The RefC backend unconditionally maps it to int64_t.  This is
-- intentional: it avoids ABI surprises on 32-bit targets and matches the
-- behaviour of every other Idris2 backend.  Idris code that calls C via FFI
-- and needs to match C `int` (32-bit on all common ABIs) should use Int32
-- rather than Int.
cPrimType IntType = "Int64"
cPrimType Int8Type = "Int8"
cPrimType Int16Type = "Int16"
cPrimType Int32Type = "Int32"
cPrimType Int64Type = "Int64"
cPrimType IntegerType = "Integer"
cPrimType Bits8Type = "Bits8"
cPrimType Bits16Type = "Bits16"
cPrimType Bits32Type = "Bits32"
cPrimType Bits64Type = "Bits64"
cPrimType StringType = "String"
cPrimType CharType = "Char"
cPrimType DoubleType = "Double"
cPrimType WorldType = "void"

||| Generate scheme for a primitive function.
cOp : {0 arity : Nat} -> PrimFn arity -> Vect arity String -> String
cOp (Neg ty)      [x]       = "idris2_negate_"  ++  cPrimType ty ++ "(" ++ x ++ ")"
cOp StrLength     [x]       = "stringLength(" ++ x ++ ")"
cOp StrHead       [x]       = "head(" ++ x ++ ")"
cOp StrTail       [x]       = "tail(" ++ x ++ ")"
cOp StrReverse    [x]       = "reverse(" ++ x ++ ")"
cOp (Cast i o)    [x]       = "idris2_cast_" ++ (cPrimType i) ++ "_to_" ++ (cPrimType o) ++ "(" ++ x ++ ")"
cOp DoubleExp     [x]       = "idris2_mkDouble(exp(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleLog     [x]       = "idris2_mkDouble(log(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoublePow     [x, y]    = "idris2_mkDouble(pow(idris2_vp_to_Double(" ++ x ++ "), idris2_vp_to_Double(" ++ y ++ ")))"
cOp DoubleSin     [x]       = "idris2_mkDouble(sin(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleCos     [x]       = "idris2_mkDouble(cos(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleTan     [x]       = "idris2_mkDouble(tan(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleASin    [x]       = "idris2_mkDouble(asin(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleACos    [x]       = "idris2_mkDouble(acos(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleATan    [x]       = "idris2_mkDouble(atan(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleSqrt    [x]       = "idris2_mkDouble(sqrt(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleFloor   [x]       = "idris2_mkDouble(floor(idris2_vp_to_Double(" ++ x ++ ")))"
cOp DoubleCeiling [x]       = "idris2_mkDouble(ceil(idris2_vp_to_Double(" ++ x ++ ")))"
cOp (Add ty)      [x, y]    = "idris2_add_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (Sub ty)      [x, y]    = "idris2_sub_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (Mul ty)      [x, y]    = "idris2_mul_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (Div ty)      [x, y]    = "idris2_div_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (Mod ty)      [x, y]    = "idris2_mod_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (ShiftL ty)   [x, y]    = "idris2_shiftl_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (ShiftR ty)   [x, y]    = "idris2_shiftr_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (BAnd ty)     [x, y]    = "idris2_and_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (BOr ty)      [x, y]    = "idris2_or_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (BXOr ty)     [x, y]    = "idris2_xor_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (LT ty)       [x, y]    = "idris2_lt_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (GT ty)       [x, y]    = "idris2_gt_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (EQ ty)       [x, y]    = "idris2_eq_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (LTE ty)      [x, y]    = "idris2_lte_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp (GTE ty)      [x, y]    = "idris2_gte_" ++ cPrimType ty ++ "(" ++ x ++ ", " ++ y ++ ")"
cOp StrIndex      [x, i]    = "strIndex(" ++ x ++ ", " ++ i ++ ")"
cOp StrCons       [x, y]    = "strCons(" ++ x ++ ", " ++ y ++ ")"
cOp StrAppend     [x, y]    = "strAppend(" ++ x ++ ", " ++ y ++ ")"
cOp StrSubstr     [x, y, z] = "strSubstr(" ++ x ++ ", " ++ y  ++ ", " ++ z ++ ")"
cOp BelieveMe     [_, _, x] = "idris2_newReference(" ++ x ++ ")"
cOp Crash         [_, msg]  = "idris2_crash(" ++ msg ++ ");"

varName : AVar -> String
varName (ALocal i) = "var_" ++ (show i)
varName (ANull)    = "NULL"

data ArgCounter : Type where
data EnvTracker : Type where
data FunctionDefinitions : Type where
data IndentLevel : Type where
data HeaderFiles : Type where
data StructDecls : Type where
data CallbackDecls : Type where
data ConstDef
  = CDI64 String
  | CDB64 String
  | CDDb  String
  | CDStr String

constantName : ConstDef -> String
constantName = \case
  CDI64 x => go "Int64" x
  CDB64 x => go "Bits64" x
  CDDb x  => go "Double" x
  CDStr x => go "String" x
  where go : String -> String -> String
        go x y = "idris2_constant_\{x}_\{y}"

ReuseMap = SortedMap Name String
Owned = SortedSet AVar

FusionConsumer : Type
FusionConsumer = (Bool, Int, Int, String -> List String)

||| Environment for precise reference counting.
||| If variable borrowed (that is, it is not in the owned set) when used, call a function idris2_newReference.
||| If variable owned, then use it directly.
||| Reuse Map contains the name of the reusable constructor and variable
record Env where
  constructor MkEnv
  owned : Owned
  reuseMap : ReuseMap
  letBodyUses : SortedMap Int (SortedSet AVar)
  immortalLocals : SortedSet AVar
  primitiveComparisons : SortedMap Name (PrimType, String)
  bits64Locals : SortedSet AVar
  nilLocals : SortedSet AVar
  fusionProducers : SortedMap Name Bits64
  fusionConsumers : SortedMap Name FusionConsumer
  directReturns : SortedMap Name Nat

-- Each ANF let binder has a distinct local number within a function.
-- Save its continuation's free variables while walking bottom-up, so
-- emitting a long sequence of lets need not rescan each remaining suffix.
letBodyFreeVariables : ANF -> (SortedSet AVar, SortedMap Int (SortedSet AVar))
letBodyFreeVariables = collect empty where
    collect : SortedMap Int (SortedSet AVar) -> ANF
           -> (SortedSet AVar, SortedMap Int (SortedSet AVar))
    collect cache (ALet _ var value body) =
        let (bodyVars, bodyCache) = collect cache body
            (valueVars, both) = collect (insert var bodyVars bodyCache) value in
            (union (delete (ALocal var) bodyVars) valueVars, both)
    collect cache (AConCase _ sc alts def) =
        let (defVars, defCache) = maybe (empty, cache) (collect cache) def
            (vars, next) = foldl (\(seen, acc), (MkAConAlt _ _ _ args body) =>
                let (bodyVars, afterBody) = collect acc body in
                    (union seen (difference bodyVars (fromList (map ALocal args))), afterBody))
                (defVars, defCache) alts in
            (insert sc vars, next)
    collect cache (AConstCase _ sc alts def) =
        let (defVars, defCache) = maybe (empty, cache) (collect cache) def
            (vars, next) = foldl (\(seen, acc), (MkAConstAlt _ body) =>
                let (bodyVars, afterBody) = collect acc body in
                    (union seen bodyVars, afterBody)) (defVars, defCache) alts in
            (insert sc vars, next)
    collect cache node = (freeVariables node, cache)

------------------------------------------------------------------------
-- Output generation: using a difference list for efficient append

data OutfileText : Type where

Output : Type
Output = DList String

------------------------------------------------------------------------

getNextCounter : {auto a : Ref ArgCounter Nat} -> Core String
getNextCounter = do
    c <- get ArgCounter
    put ArgCounter (S c)
    pure $ show c

getNewVarThatWillNotBeFreedAtEndOfBlock : {auto a : Ref ArgCounter Nat} -> Core String
getNewVarThatWillNotBeFreedAtEndOfBlock = pure $ "tmp_" ++ !(getNextCounter)


maxLineLengthForComment : Nat
maxLineLengthForComment = 60

lJust : (line:String) -> (fillPos:Nat) -> (filler:Char) -> String
lJust line fillPos filler =
    let n = length line in
    case isLTE n fillPos of
        (Yes prf) =>
            let missing = minus fillPos n
                fillBlock = pack (replicate missing filler)
            in
            line ++ fillBlock
        (No _) => line

increaseIndentation : {auto il : Ref IndentLevel Nat} -> Core ()
increaseIndentation = update IndentLevel S

decreaseIndentation : {auto il : Ref IndentLevel Nat} -> Core ()
decreaseIndentation = update IndentLevel pred

indentation : {auto il : Ref IndentLevel Nat} -> Core String
indentation = do
    iLevel <- get IndentLevel
    pure $ pack $ replicate (4 * iLevel) ' '

emit
  : {auto oft : Ref OutfileText Output} ->
    {auto il : Ref IndentLevel Nat} ->
    FC -> String -> Core ()
emit EmptyFC line = do
    indent <- indentation
    update OutfileText (flip snoc (indent ++ line))
emit fc line = do
    -- Emit a #line directive for concrete source locations (MkFC only, not virtual).
    -- This lets C compilers and debuggers (gdb/lldb) map generated C back to the
    -- original Idris source file and line.
    case fc of
        MkFC origin (startLine, _) _ =>
            update OutfileText $ flip snoc $
                "#line " ++ show (startLine + 1) ++ " " ++ cStringQuoted (show origin)
        _ => pure ()
    let comment = "// " ++ show fc
    indent <- indentation
    let indentedLine = indent ++ line
    update OutfileText $ case isLTE (length indentedLine) maxLineLengthForComment of
        (Yes _) => flip snoc (lJust indentedLine maxLineLengthForComment ' ' ++ " " ++ comment)
        (No _)  => flip appendR [indentedLine, (lJust ""   maxLineLengthForComment ' ' ++ " " ++ comment)]

applyFunctionToVars : {auto oft : Ref OutfileText Output}
                    -> {auto il : Ref IndentLevel Nat}
                    -> String
                    -> List String
                    -> Core ()
applyFunctionToVars fun vars = traverse_ (\v => emit EmptyFC $ fun ++ "(" ++ v ++ ");" ) vars

removeVars : {auto oft : Ref OutfileText Output}
           -> {auto il : Ref IndentLevel Nat}
           -> List String
           -> Core ()
removeVars = applyFunctionToVars "idris2_removeReference"

dupVars : {auto oft : Ref OutfileText Output}
           -> {auto il : Ref IndentLevel Nat}
           -> List String
           -> Core ()
dupVars = applyFunctionToVars "idris2_newReference"


removeReuseConstructors : {auto oft : Ref OutfileText Output}
                        -> {auto il : Ref IndentLevel Nat}
                        -> List String
                        -> Core ()
removeReuseConstructors = applyFunctionToVars "idris2_removeReuseConstructor"

-- Int32 and Bits32 may allocate on a 32-bit target. Keep their ordinary
-- ownership operations unless code generation knows the target representation.
immortalLiteral : ANF -> Bool
immortalLiteral (APrimVal _ (I _)) = True
immortalLiteral (APrimVal _ (I8 _)) = True
immortalLiteral (APrimVal _ (I16 _)) = True
immortalLiteral (APrimVal _ (I64 _)) = True
immortalLiteral (APrimVal _ (B8 _)) = True
immortalLiteral (APrimVal _ (B16 _)) = True
immortalLiteral (APrimVal _ (B64 _)) = True
immortalLiteral (APrimVal _ (Db _)) = True
immortalLiteral (APrimVal _ (Ch _)) = True
immortalLiteral (APrimVal _ (Str _)) = True
immortalLiteral (APrimVal _ (BI n)) = n >= 0 && n < 100
immortalLiteral _ = False

avarToC : Env -> AVar -> String
avarToC env var =
    if contains var env.owned || contains var env.immortalLocals then varName var
        -- case when the variable is borrowed
    else "idris2_newReference(" ++ varName var ++ ")"

avarsToC : Env -> List AVar -> List String
avarsToC _ [] = []
avarsToC env (v :: vars) =
    avarToC env v :: avarsToC ({owned $= delete v} env) vars

-- External primitives mix transferred payloads with borrowed containers and
-- ignored type/world arguments. Only transferred arguments need a retained
-- reference when borrowed by the surrounding ANF body.
externalArgsToC : Owned -> List Nat -> Nat -> List AVar -> List String
externalArgsToC _ _ _ [] = []
externalArgsToC owned consuming i (v :: vs) =
    if elem i consuming
       then let arg = if contains v owned then varName v
                         else "idris2_newReference(" ++ varName v ++ ")"
            in arg :: externalArgsToC (delete v owned) consuming (S i) vs
       else varName v :: externalArgsToC owned consuming (S i) vs

moveFromOwnedToBorrowed : Env -> SortedSet AVar -> Env
moveFromOwnedToBorrowed env vars = { owned $= (`difference` vars) } env

fillArgs : {auto oft : Ref OutfileText Output}
         -> {auto il : Ref IndentLevel Nat}
         -> Env
         -> String
         -> List AVar
         -> Nat
         -> Core ()
fillArgs _ _ [] _ = pure ()
fillArgs env arglist (v :: vars) k = do
    let ownedVars = if contains v env.owned then singleton v else empty
    emit EmptyFC $ "\{arglist}[\{show k}] = \{avarToC env v};"
    fillArgs (moveFromOwnedToBorrowed env ownedVars) arglist vars (S k)

makeClosure : {auto a : Ref ArgCounter Nat}
            -> {auto oft : Ref OutfileText Output}
            -> {auto il : Ref IndentLevel Nat}
            -> {auto e : Ref EnvTracker Env}
            -> FC
            -> Name
            -> List AVar
            -> Nat
            -> Core String
makeClosure fc n args missing = do
    let closure = "closure_\{!(getNextCounter)}"
    let nargs = length args
    emit fc "Value *\{closure} = (Value *)idris2_mkClosure((Value *(*)())\{cName n}, \{show $ nargs + missing}, \{show nargs});"
    fillArgs !(get EnvTracker) "((Value_Closure*)\{closure})->args" args 0
    pure closure

-- When changing this number, also change idris2_dispatch_closure in runtime.c.
-- Functions with arity ≤ MaxExtractFunArgs are called with individual Value*
-- arguments (FUN0…FUN16 in runtime.c), which lets the C compiler use
-- registers and inline calls.  Functions with arity > MaxExtractFunArgs use
-- the FUNStar calling convention: Value *f(Value **xs).  Both paths are
-- TCO-correct: tail calls return a fully-applied closure that the outermost
-- idris2_trampoline loop dispatches without growing the C stack.
--
-- Raising this limit requires adding corresponding FUNn typedefs and switch
-- cases to support/refc/runtime.c.  In C89 the maximum parameter count is 31;
-- C99 allows at least 127.  The current value of 16 is a practical sweet-spot.
MaxExtractFunArgs : Nat
MaxExtractFunArgs = 16

integer_switch : List AConstAlt -> Bool
integer_switch [] = True
integer_switch (MkAConstAlt c _  :: _) =
    case c of
        (I x) => True
        (I8 x) => True
        (I16 x) => True
        (I32 x) => True
        (I64 x) => True
        (B8 x) => True
        (B16 x) => True
        (B32 x) => True
        (B64 x) => True
        (BI x) => True
        (Ch x) => True
        _ => False

-- BI alternatives require exact comparison with the Integer representation.
-- Extracting only the low 64 bits would let a large value match a small pattern.
bigint_switch : List AConstAlt -> Bool
bigint_switch [] = False
bigint_switch (MkAConstAlt (BI _) _ :: _) = True
bigint_switch _ = False

const2Integer : Constant -> Integer -> String
const2Integer c i =
    case c of
        (I x) => showIntMin x
        (I8 x) => "INT8_C(\{show x})"
        (I16 x) => "INT16_C(\{show x})"
        (I32 x) => "INT32_C(\{show x})"
        (I64 x) => showInt64Min x
        (BI x) => show x
        (Ch x) => escapeChar x
        (B8 x) => "UINT8_C(\{show x})"
        (B16 x) => "UINT16_C(\{show x})"
        (B32 x) => "UINT32_C(\{show x})"
        (B64 x) => "UINT64_C(\{show x})"
        _ => show i

record ConstructorTail where
    constructor MkConstructorTail
    loc : FC
    name : Name
    info : ConInfo
    tag : Maybe Int
    fields : List AVar
    destination : Nat
    owner : Env

data TailPositionStatus
    = InTailPosition
    | InSelfTailPosition Name (List Int) Bool
    | InConstructorTailPosition (List Int) ConstructorTail
    | NotInTailPosition

-- Only move a constructor with a single recursive result field. The other
-- fields are already evaluated ANF variables.
constructorTailField : Int -> ConInfo -> List AVar -> Maybe Nat
constructorTailField result info fields =
    if info == NIL || info == NOTHING || info == ZERO || info == UNIT
        then Nothing
        else case Data.List.findIndices (== ALocal result) fields of
            [field] => Just field
            _ => Nothing

-- Arguments may have their own let bindings inside the recursive RHS.
endsInSelfCall : Name -> Nat -> ANF -> Bool
endsInSelfCall target arity (ALet _ _ _ body) = endsInSelfCall target arity body
endsInSelfCall target arity (AAppName _ Nothing n args) = n == target && length args == arity
endsInSelfCall _ _ _ = False

hasSelfTail : Name -> Nat -> Bool -> ANF -> Bool
hasSelfTail target arity _ (ALet _ var value (ACon _ _ info _ fields)) =
    endsInSelfCall target arity value && isJust (constructorTailField var info fields)
hasSelfTail target arity underConstructor (ALet _ _ _ body) =
    hasSelfTail target arity underConstructor body
hasSelfTail target arity underConstructor (AConCase _ _ alts def) =
    any (\(MkAConAlt _ _ _ _ body) => hasSelfTail target arity underConstructor body) alts
    || any (hasSelfTail target arity underConstructor) def
hasSelfTail target arity underConstructor (AConstCase _ _ alts def) =
    any (\(MkAConstAlt _ body) => hasSelfTail target arity underConstructor body) alts
    || any (hasSelfTail target arity underConstructor) def
hasSelfTail target arity False (AAppName _ Nothing n args) = n == target && length args == arity
hasSelfTail _ _ _ _ = False

-- Materialize all argument references before overwriting any C parameter.
-- The same owned/borrowed accounting as a closure handles duplicate args.
restartSelf : {auto a : Ref ArgCounter Nat}
           -> {auto oft : Ref OutfileText Output}
           -> {auto il : Ref IndentLevel Nat}
           -> FC -> Env -> List Int -> List AVar -> Core String
restartSelf fc env params args = do
    next <- traverse (\arg => do
        tmp <- getNextCounter
        let name = "self_arg_\{tmp}"
        emit fc "Value *\{name} = \{arg};"
        pure name) (avarsToC env args)
    traverse_ (\(parameter, value) => emit fc "var_\{show parameter} = \{value};") (zip params next)
    emit fc "continue;"
    pure "NULL"

||| The function takes as arguments the current ReuseMap and the constructors that will be used.
||| Returns constructor variables to remove and constructors to reuse.
dropUnusedReuseCons : ReuseMap -> SortedSet Name -> (List String, ReuseMap)
dropUnusedReuseCons reuseMap usedCons =
    -- if there is no constructor named by that name, then the reuse constructor is deleted
    let dropReuseMap = differenceMap reuseMap usedCons in
    let actualReuseMap = intersectionMap reuseMap usedCons in
    (values dropReuseMap, actualReuseMap)

||| The function takes as arguments the current owned vars and set vars that will be used.
||| Returns variables to remove and actual owned vars.
dropUnusedOwnedVars : Owned -> SortedSet AVar -> (List String, Owned)
dropUnusedOwnedVars owned usedVars =
    let actualOwned = intersection owned usedVars in
    let shouldDrop = difference owned actualOwned in
    (varName <$> Prelude.toList shouldDrop, actualOwned)

-- Evidence that an erased ANF local contains a Bits64, independent
-- of the List constructor's erased element-type argument.
isBits64Value : SortedSet AVar -> ANF -> Bool
isBits64Value known (AV _ var) = contains var known
isBits64Value _ (APrimVal _ (B64 _)) = True
isBits64Value known (ALet _ i value body) =
    isBits64Value (if isBits64Value known value then insert (ALocal i) known else known) body
isBits64Value _ (AOp _ _ (Add Bits64Type) _) = True
isBits64Value _ (AOp _ _ (Sub Bits64Type) _) = True
isBits64Value _ (AOp _ _ (Mul Bits64Type) _) = True
isBits64Value _ (AOp _ _ (Div Bits64Type) _) = True
isBits64Value _ (AOp _ _ (Mod Bits64Type) _) = True
isBits64Value _ (AOp _ _ (Neg Bits64Type) _) = True
isBits64Value _ (AOp _ _ (BAnd Bits64Type) _) = True
isBits64Value _ (AOp _ _ (BOr Bits64Type) _) = True
isBits64Value _ (AOp _ _ (BXOr Bits64Type) _) = True
isBits64Value _ (AOp _ _ (ShiftL Bits64Type) _) = True
isBits64Value _ (AOp _ _ (ShiftR Bits64Type) _) = True
isBits64Value _ (AOp _ _ (Cast _ Bits64Type) _) = True
isBits64Value _ _ = False

-- if the constructor is unique use it, otherwise add it to should drop vars and create null constructor
addReuseConstructor : {auto a : Ref ArgCounter Nat}
                    -> {auto oft : Ref OutfileText Output}
                    -> {auto il : Ref IndentLevel Nat}
                    -> ReuseMap
                    -> String
                    -> Name
                    -> Maybe String
                    -> List String
                    -> SortedSet Name
                    -> List String
                    -> SortedMap Name String
                    -> Core (List String, SortedMap Name String)
addReuseConstructor reuseMap sc conName headFieldName conArgs consts shouldDrop actualReuseConsts =
    -- to avoid conflicts, we check that there is no constructor with the same name in reuse map
    -- we also check that the constructor will be used later and that the variable will be deleted
    if (isNothing $ SortedMap.lookup conName reuseMap)
       && contains conName consts
       && (isJust $ find (== sc) shouldDrop) then do
        let constr = "constructor_" ++ !(getNextCounter)
        emit EmptyFC $ "Value_Constructor* " ++ constr ++ " = NULL;"
        -- If the constructor variable is unique (has 1 reference), then assign it for reuse
        let reusable : String = case headFieldName of
                Just _ => "!idris2_hasInlineListHead(\{sc}) && "
                Nothing => ""
        emit EmptyFC $ "if (\{reusable}idris2_isUnique(\{sc})) {"
        increaseIndentation
        emit EmptyFC $ constr ++ " = (Value_Constructor*)" ++ sc ++ ";"
        emit EmptyFC $ "atomic_store_explicit(&" ++ constr ++ "->header.acyclic, 0, memory_order_relaxed);"
        -- Fields have been extracted into owned locals. Detach all edges
        -- before dropping unused fields: decref/finalizers may collect, and
        -- a buffered shell must not expose stale or already-moved pointers.
        emit EmptyFC $ "for (int reuse_i = 0; reuse_i < " ++ constr ++ "->total; ++reuse_i) " ++ constr ++ "->args[reuse_i] = NULL;"
        removeVars (filter (\arg => elem arg shouldDrop) conArgs)
        decreaseIndentation
        emit EmptyFC "}"
        -- Otherwise, delete and duplicate constructor variables
        emit EmptyFC "else {"
        increaseIndentation
        -- remove dup and remove if they are executed for the same argument
        retainFields (conArgs \\ shouldDrop)
        removeVars [sc]
        decreaseIndentation
        emit EmptyFC "}"
        pure (shouldDrop \\ (sc :: conArgs), insert conName constr actualReuseConsts)
    else do
        retainFields $ conArgs \\ shouldDrop
        pure (shouldDrop \\ conArgs, actualReuseConsts)
  where
    retainFields : List String -> Core ()
    retainFields = traverse_ $ \field =>
        if Just field == headFieldName
            then emit EmptyFC "idris2_retainListHead(\{sc}, \{field});"
            else dupVars [field]

-- Only a syntactically empty list, including a local binding inside
-- the producer expression, can seed a fused pipeline.
fusionProducerCall : SortedSet AVar -> ANF -> Maybe (Name, AVar, AVar)
fusionProducerCall nils (ALet _ i (ACon _ _ NIL _ []) body) =
    fusionProducerCall (insert (ALocal i) nils) body
fusionProducerCall nils (AAppName _ Nothing name [count, seed, initial]) =
    if initial == ANull || contains initial nils then Just (name, count, seed) else Nothing
fusionProducerCall _ _ = Nothing

fusionConsumerCall : Int -> ANF -> Maybe (Name, Bool, Either Bits64 AVar)
fusionConsumerCall list (AAppName _ Nothing name [a, b]) =
    if a == ALocal list && b /= a && b /= ANull then Just (name, True, Right b)
    else if b == ALocal list && a /= b && a /= ANull then Just (name, False, Right a)
    else Nothing
fusionConsumerCall list (ALet _ i (APrimVal _ (B64 literal)) body) = do
    (name, listFirst, Right initial) <- fusionConsumerCall list body | _ => Nothing
    if initial == ALocal i then Just (name, listFirst, Left literal) else Nothing
fusionConsumerCall _ _ = Nothing

-- Matching the whole let plus its continuation proves single consumption.
-- Both callees were checked independently before creating this plan.
fusionCall : Env -> Int -> ANF -> ANF
           -> Maybe (AVar, AVar, Either Bits64 AVar, Bits64, Int, Int, String -> List String)
fusionCall env list value body = do
    (producer, count, seed) <- fusionProducerCall env.nilLocals value
    (consumer, listFirst, initial) <- fusionConsumerCall list body
    if count == ANull || seed == ANull then Nothing else do
        step <- lookup producer env.fusionProducers
        (wantFirst, acc, head, emitUpdate) <- lookup consumer env.fusionConsumers
        if listFirst == wantFirst
            then Just (count, seed, initial, step, acc, head, emitUpdate)
            else Nothing

-- A known-callback fold is pure scalar arithmetic. Only accept a
-- literal initializer or an already evaluated local, so interleaving
-- updates cannot reorder effects or introduce a dependency between folds.
sharedFoldValue : Env -> ANF -> Maybe (AVar, Either Bits64 AVar, FusionConsumer)
sharedFoldValue env (AAppName _ Nothing name [init, list]) = do
    MN _ _ <- Just name | _ => Nothing
    if not (isPrefixOf "__idris2_refc_known_fold_" (cName name))
       then Nothing else do
        plan@(False, _, _, _) <- lookup name env.fusionConsumers | _ => Nothing
        if init == ANull || list == ANull then Nothing else Just (list, Right init, plan)
sharedFoldValue env (ALet _ local (APrimVal _ (B64 literal)) body) = do
    (list, Right init, plan) <- sharedFoldValue env body | _ => Nothing
    if init == ALocal local then Just (list, Left literal, plan) else Nothing
sharedFoldValue _ _ = Nothing

sharedFoldPair : Env -> Int -> ANF -> ANF
    -> Maybe (AVar, Either Bits64 AVar, FusionConsumer, Int, Either Bits64 AVar, FusionConsumer, ANF)
sharedFoldPair env first value (ALet _ second other body) = do
    (list, start1, left) <- sharedFoldValue env value
    (otherList, start2, right) <- sharedFoldValue env other
    if list /= otherList || start2 == Right (ALocal first)
        then Nothing
        else Just (list, start1, left, second, start2, right, body)
sharedFoldPair _ _ _ _ = Nothing

mutual
    concaseBody : {auto a : Ref ArgCounter Nat}
                 -> {auto e : Ref EnvTracker Env}
                 -> {auto oft : Ref OutfileText Output}
                 -> {auto il : Ref IndentLevel Nat}
                 -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
                 -> Env
                 -> String -> String -> List Int -> ANF -> TailPositionStatus
                 -> Core ()
    concaseBody env returnvar expr args body tailPosition = do
        increaseIndentation
        _ <- foldlC (\k, arg => do
            emit emptyFC "Value *var_\{show arg} = ((Value_Constructor*)\{expr})->args[\{show k}];"
            pure (S k) ) 0 args

        let (shouldDrop, actualOwned) = dropUnusedOwnedVars env.owned (freeVariables body)
        let usedCons = usedConstructors body
        let (dropReuseCons, actualReuseMap) = dropUnusedReuseCons env.reuseMap usedCons
        put EnvTracker ({owned := actualOwned, reuseMap := actualReuseMap} env)
        removeVars shouldDrop
        removeReuseConstructors dropReuseCons
        emit emptyFC "\{returnvar} = \{!(cStatementsFromANF body tailPosition)};"
        decreaseIndentation

    ordinaryLet : {auto a : Ref ArgCounter Nat}
               -> {auto oft : Ref OutfileText Output}
               -> {auto il : Ref IndentLevel Nat}
               -> {auto e : Ref EnvTracker Env}
               -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
               -> Env -> FC -> Int -> ANF -> ANF -> TailPositionStatus -> Core String
    ordinaryLet env fc var value body tailPosition =
        case sharedFoldPair env var value body of
            Just (list, start1, left, second, start2, right, rest) =>
                sharedFoldLet env fc var list start1 left second start2 right rest tailPosition
            Nothing => ordinaryFusionLet env fc var value body tailPosition

    ordinaryFusionLet : {auto a : Ref ArgCounter Nat}
               -> {auto oft : Ref OutfileText Output}
               -> {auto il : Ref IndentLevel Nat}
               -> {auto e : Ref EnvTracker Env}
               -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
               -> Env -> FC -> Int -> ANF -> ANF -> TailPositionStatus -> Core String
    ordinaryFusionLet env fc var value body tailPosition =
        case fusionCall env var value body of
            Just (count, seed, initial, step, acc, head, emitUpdate) => do
                k <- getNextCounter
                let n = "fused_count_" ++ k
                let x = "fused_head_" ++ k
                let result = "fused_acc_" ++ k
                emit fc "uint64_t \{n} = idris2_vp_to_Bits64(\{varName count});"
                emit fc "uint64_t \{x} = idris2_vp_to_Bits64(\{varName seed});"
                let start : String = case initial of
                        Left literal => "UINT64_C(\{show literal})"
                        Right arg => "idris2_vp_to_Bits64(\{varName arg})"
                let inputs = fromList [count, seed]
                let boxed = either (const inputs) (\arg => insert arg inputs) initial
                emit fc "uint64_t \{result} = \{start};"
                let consumed = difference (intersection env.owned boxed) env.immortalLocals
                removeVars (map varName $ Prelude.toList consumed)
                let delta = "UINT64_C(\{show step})"
                emit fc "\{x} += (\{n} - UINT64_C(1)) * \{delta};"
                emit fc "for (; \{n} != 0; --\{n}, \{x} -= \{delta}) {"
                increaseIndentation
                emit fc "idris2_safepoint_poll();"
                emit fc "uint64_t \{varName (ALocal acc)} = \{result};"
                emit fc "uint64_t \{varName (ALocal head)} = \{x};"
                traverse_ (emit fc) (emitUpdate result)
                decreaseIndentation
                emit fc "}"
                pure "idris2_mkBits64(\{result})"
            Nothing => ordinaryBoxedLet env fc var value body tailPosition

    sharedFoldLet : {auto a : Ref ArgCounter Nat}
        -> {auto oft : Ref OutfileText Output}
        -> {auto il : Ref IndentLevel Nat}
        -> {auto e : Ref EnvTracker Env}
        -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
        -> Env -> FC -> Int -> AVar -> Either Bits64 AVar -> FusionConsumer
        -> Int -> Either Bits64 AVar -> FusionConsumer -> ANF -> TailPositionStatus -> Core String
    sharedFoldLet env fc first list start1 left second start2 right rest position = do
        k <- getNextCounter
        let items = "shared_fold_items_" ++ k
        let leftAcc = "shared_fold_left_" ++ k
        let rightAcc = "shared_fold_right_" ++ k
        let headValue = "shared_fold_head_" ++ k
        let needed = freeVariables rest
        let retained = intersection env.owned needed
        let takeList = contains list env.owned && not (contains list needed)
        let seeds = fromList (either (const []) pure start1 ++ either (const []) pure start2)
        let release = difference (difference (intersection env.owned seeds) retained) env.immortalLocals
        let initial : Either Bits64 AVar -> String
            initial (Left n) = "UINT64_C(\{show n})"
            initial (Right v) = "idris2_vp_to_Bits64(\{varName v})"
        emit fc "Value *\{items} = \{varName list};"
        emit fc "uint64_t \{leftAcc} = \{initial start1};"
        emit fc "uint64_t \{rightAcc} = \{initial start2};"
        removeVars (map varName $ Prelude.toList release)
        emit fc "while (\{items}) {"
        increaseIndentation
        emit fc "idris2_safepoint_poll();"
        emit fc "Value_Constructor *node = (Value_Constructor *)\{items};"
        emit fc "uint64_t \{headValue} = idris2_listHeadBits64(node);"
        emit fc $ items ++ " = " ++ (if takeList then "idris2_consumeListTail(node);" else "node->args[1];")
        let emitStep : String -> FusionConsumer -> Core ()
            emitStep accum (_, acc, head, update) = do
                emit fc "{"
                increaseIndentation
                emit fc "uint64_t \{varName (ALocal acc)} = \{accum};"
                emit fc "uint64_t \{varName (ALocal head)} = \{headValue};"
                traverse_ (emit fc) (update accum)
                decreaseIndentation
                emit fc "}"
        emitStep leftAcc left
        emitStep rightAcc right
        decreaseIndentation
        emit fc "}"
        let results = filter (\(i, _) => contains (ALocal i) needed)
                             [(first, leftAcc), (second, rightAcc)]
        traverse_ (\(i, acc) => emit fc "Value *\{varName (ALocal i)} = idris2_mkBits64(\{acc});") results
        let boxed = fromList (map (ALocal . fst) results)
        put EnvTracker ({owned := union retained boxed,
                         bits64Locals $= union boxed} env)
        cStatementsFromANF rest position

    ordinaryBoxedLet : {auto a : Ref ArgCounter Nat}
                    -> {auto oft : Ref OutfileText Output}
                    -> {auto il : Ref IndentLevel Nat}
                    -> {auto e : Ref EnvTracker Env}
                    -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
                    -> Env -> FC -> Int -> ANF -> ANF -> TailPositionStatus -> Core String
    ordinaryBoxedLet env fc var value body tailPosition = do
        let usedVars = case lookup var env.letBodyUses of
                Just cached => cached
                Nothing => freeVariables body
        let borrowVal = intersection env.owned (delete (ALocal var) usedVars)
        let owned' = if contains (ALocal var) usedVars then insert (ALocal var) borrowVal else borrowVal
        let usedCons = usedConstructors value
        -- When translating value into C, we borrow variables that will be used in body
        let valueEnv = { reuseMap $= (`intersectionMap` usedCons) } (moveFromOwnedToBorrowed env borrowVal)
        put EnvTracker valueEnv
        emit fc $ "Value * var_\{show var} = \{!(cStatementsFromANF value NotInTailPosition)};"
        unless (contains (ALocal var) usedVars || immortalLiteral value) $
            emit fc $ "idris2_removeReference(var_\{show var});"
        let known = if immortalLiteral value then insert (ALocal var) env.immortalLocals else env.immortalLocals
        let bits = if isBits64Value env.bits64Locals value
                       then insert (ALocal var) env.bits64Locals else env.bits64Locals
        let nils : SortedSet AVar = case value of
                ACon _ _ NIL _ [] => insert (ALocal var) env.nilLocals
                _ => env.nilLocals
        put EnvTracker ({ owned := owned', reuseMap $= (`differenceMap` usedCons),
                          immortalLocals := known, bits64Locals := bits, nilLocals := nils } env)
        cStatementsFromANF body tailPosition

    -- The caller still owns the list somewhere outside this call. Only
    -- synchronous calls can borrow it, since a tail-call closure may escape
    -- that owning scope.
    borrowedFoldCall : Env -> Name -> List AVar -> Maybe String
    borrowedFoldCall env name [a, b] = do
        (listFirst, _, _, _) <- lookup name env.fusionConsumers
        let list = if listFirst then a else b
        let acc = if listFirst then b else a
        if list == ANull || list == acc || contains list env.owned then Nothing else
            Just ("__idris2_refc_list_borrowed_" ++ cName name ++
                  "(" ++ varName list ++ ", " ++ avarToC env acc ++ ")")
    borrowedFoldCall _ _ _ = Nothing

    boxedNamedCall : {auto a : Ref ArgCounter Nat}
                   -> {auto oft : Ref OutfileText Output}
                   -> {auto il : Ref IndentLevel Nat}
                   -> {auto e : Ref EnvTracker Env}
                   -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
                   -> FC -> Maybe LazyReason -> Name -> List AVar -> TailPositionStatus -> Core String
    boxedNamedCall fc lazy n args tailPosition = do
        let nargs = length args
        case tailPosition of
            InTailPosition => makeClosure fc n args 0
            InConstructorTailPosition params con => do
                callEnv <- get EnvTracker
                put EnvTracker con.owner
                node <- cStatementsFromANF (ACon con.loc con.name con.info con.tag con.fields) NotInTailPosition
                emit fc "*refc_destination = \{node};"
                emit fc "refc_destination = &((Value_Constructor*)\{node})->args[\{show con.destination}];"
                restartSelf fc callEnv params args
            InSelfTailPosition target params _ =>
                if isNothing lazy && n == target && nargs == length params
                    then restartSelf fc !(get EnvTracker) params args
                    else makeClosure fc n args 0
            NotInTailPosition => if nargs > MaxExtractFunArgs
                then pure "idris2_trampoline(\{!(makeClosure fc n args 0)})"
                else do
                    env <- get EnvTracker
                    case (if isNothing lazy then borrowedFoldCall env n args else Nothing) of
                        Just call => pure call
                        Nothing => do
                            let call = "\{cName n}(\{showSep ", " (avarsToC env args)})"
                            pure $ if isNothing lazy && lookup n env.directReturns == Just nargs
                                      then call else "idris2_trampoline(\{call})"

    boxedConstructor : {auto a : Ref ArgCounter Nat}
                    -> {auto oft : Ref OutfileText Output}
                    -> {auto il : Ref IndentLevel Nat}
                    -> {auto e : Ref EnvTracker Env}
                    -> {default True complete : Bool}
                    -> FC -> Name -> ConInfo -> Maybe Int -> List AVar -> Core String
    boxedConstructor {complete} fc n coninfo tag args = do
        if coninfo == NIL || coninfo == NOTHING || coninfo == ZERO || coninfo == UNIT
            then do
                -- Erased constructors have no payload storage. Drop their
                -- last-owned computed arguments instead of leaking type
                -- representations that would normally transfer to fields.
                env <- get EnvTracker
                let ignored = intersection env.owned (fromList args)
                removeVars (map varName $ Prelude.toList ignored)
                pure "(NULL /* \{show n} */)"
            else do
                env <- get EnvTracker
                let createNewConstructor = " = idris2_newConstructor("
                                 ++ (show (length args))
                                 ++ ", "  ++ maybe "-1" show tag  ++ ");"

                emit fc " // constructor \{show n}"
                constr <- case SortedMap.lookup n env.reuseMap of
                    Just constr => do
                        emit fc "if (! \{constr}) {"
                        increaseIndentation
                        emit fc $ constr ++ createNewConstructor
                        decreaseIndentation
                        emit fc "}"
                        pure constr
                    Nothing => do
                        let constr = "constructor_\{!(getNextCounter)}"
                        emit fc $ "Value_Constructor* " ++ constr ++ createNewConstructor
                        when (Nothing == tag) $ emit fc "\{constr}->name = idris2_constr_\{cName n};"
                        pure constr
                fillArgs env "\{constr}->args" args 0
                when complete $ emit fc "idris2_sealConstructor(\{constr});"
                pure "(Value*)\{constr}"

    cStatementsFromANF : {auto a : Ref ArgCounter Nat}
                      -> {auto oft : Ref OutfileText Output}
                      -> {auto il : Ref IndentLevel Nat}
                      -> {auto e : Ref EnvTracker Env}
                      -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
                      -> ANF
                      -> TailPositionStatus
                      -> Core String

    cStatementsFromANF (AV fc x) _ = pure $ avarToC !(get EnvTracker) x
    cStatementsFromANF (AAppName fc Nothing n [x, y]) NotInTailPosition = do
        env <- get EnvTracker
        case lookup n env.primitiveComparisons of
            Just (ty, op) => do
                let vt = "idris2_vp_to_" ++ cPrimType ty
                let out = "primitive_cmp_" ++ !(getNextCounter)
                emit fc "Value *\{out} = idris2_mkBool(\{vt}(\{varName x}) \{op} \{vt}(\{varName y}));"
                let consumed = difference (intersection env.owned (fromList [x, y])) env.immortalLocals
                removeVars (map varName $ Prelude.toList consumed)
                pure out
            Nothing => boxedNamedCall fc Nothing n [x, y] NotInTailPosition
    cStatementsFromANF (AAppName fc lazy n args) tailPosition =
        boxedNamedCall fc lazy n args tailPosition

    cStatementsFromANF (AUnderApp fc n missing args) _ = makeClosure fc n args missing
    cStatementsFromANF (AApp fc _ closure arg) tailPosition = do
       env <- get EnvTracker
       pure $ (case tailPosition of
           NotInTailPosition =>          "idris2_apply_closure"
           _                 => "idris2_tailcall_apply_closure") ++ "(\{avarToC env closure}, \{avarToC env arg})"

    cStatementsFromANF (ALet fc var value body) tailPosition = do
        env <- get EnvTracker
        case (tailPosition, body) of
            (InSelfTailPosition target params True, ACon conFC con info tag fields) =>
                case constructorTailField var info fields of
                    Just field =>
                        if endsInSelfCall target (length params) value && null (values env.reuseMap)
                            then do
                                let fields' = map (\v => if v == ALocal var then ANull else v) fields
                                -- Evaluate arguments before constructing the node. The
                                -- recursive RHS borrows any values kept by the node.
                                put EnvTracker (moveFromOwnedToBorrowed env (fromList fields'))
                                cStatementsFromANF value (InConstructorTailPosition params
                                    (MkConstructorTail conFC con info tag fields' field env))
                            else ordinaryLet env fc var value body tailPosition
                    Nothing => ordinaryLet env fc var value body tailPosition
            _ => ordinaryLet env fc var value body tailPosition

    cStatementsFromANF (ACon fc n CONS tag [head, tail]) _ = do
        env <- get EnvTracker
        if contains head env.bits64Locals && isNothing (lookup n env.reuseMap)
            then do
                let node = "constructor_\{!(getNextCounter)}"
                case avarsToC env [head, tail] of
                    [h, t] => do
                        emit fc "Value *\{node} = idris2_newBits64Cons(\{h}, \{t}, \{maybe "-1" show tag});"
                        emit fc "idris2_sealConstructor((Value_Constructor *)\{node});"
                        pure node
                    _ => throw $ InternalError "[refc] invalid Bits64 cons arguments"
            else boxedConstructor fc n CONS tag [head, tail]
    cStatementsFromANF (ACon fc n coninfo tag args) _ =
        boxedConstructor fc n coninfo tag args

    cStatementsFromANF (AOp fc _ op args) _ = do
        let resultVar = "primVar_" ++ !(getNextCounter)
        let argsVect : Env -> Vect ar AVar -> Vect ar String
            argsVect _ [] = []
            argsVect env (v :: vars) =
              let ownedVars = if contains v env.owned then singleton v else empty
              in (avarToC env v) :: argsVect (moveFromOwnedToBorrowed env ownedVars) vars

        env <- get EnvTracker
        emit fc $ "Value *" ++ resultVar ++ " = " ++ cOp op (argsVect env args) ++ ";"
        -- Primitive operations borrow their operands up to this release.
        removeVars $ map varName $ filter (\v => not (contains v env.immortalLocals)) (toList args)
        pure resultVar

    cStatementsFromANF (AExtPrim fc Nothing (MN "refcAppendStrings" 0) args) _ = do
        env <- get EnvTracker
        let suffix = !(getNextCounter)
        let parts = "append_parts_" ++ suffix
        let lengths = "append_lengths_" ++ suffix
        let count = show (length args)
        let result = "append_result_" ++ suffix
        emit fc "Value *\{parts}[\{count}] = {\{showSep ", " (map varName args)}};"
        emit fc "size_t \{lengths}[\{count}];"
        emit fc "Value *\{result} = idris2_appendStrings(\{count}, \{parts}, \{lengths});"
        let release = difference (intersection env.owned (fromList args)) env.immortalLocals
        removeVars (map varName $ Prelude.toList release)
        pure result

    cStatementsFromANF (AExtPrim fc Nothing (DN "refcFixedSchemaScalar" worker)
                                (buffer :: offset :: fallback :: world :: captures)) _ = do
        env <- get EnvTracker
        let suffix = !(getNextCounter)
        let rawBuffer = "schema_buffer_" ++ suffix
        let rawOffset = "schema_offset_" ++ suffix
        let first = "schema_first_" ++ suffix
        let second = "schema_second_" ++ suffix
        let result = "schema_result_" ++ suffix
        let scalars = map (\v => "idris2_vp_to_Bits64(\{varName v})") captures
        let call = "__idris2_refc_scalar_\{cName worker}(\{showSep ", " (scalars ++ [first, second])})"
        emit fc "void *\{rawBuffer} = ((Value_Buffer *)\{varName buffer})->buffer;"
        emit fc "int64_t \{rawOffset} = idris2_vp_to_Int64(\{varName offset});"
        emit fc "Value *\{result};"
        emit fc "if (idris2_fixedBufferFits(\{rawBuffer}, \{rawOffset}, 16)) {"
        emit fc "    uint64_t \{first} = idris2_getDenseBits64(\{rawBuffer}, \{rawOffset});"
        emit fc "    uint64_t \{second} = idris2_getDenseBits64(\{rawBuffer}, \{rawOffset} + 8);"
        emit fc "    \{result} = idris2_mkBits64(\{call});"
        emit fc "} else {"
        emit fc "    \{result} = idris2_newReference(\{varName fallback});"
        emit fc "}"
        let used = fromList (buffer :: offset :: fallback :: world :: captures)
        let release = difference (intersection env.owned used) env.immortalLocals
        removeVars (map varName $ Prelude.toList release)
        pure result

    cStatementsFromANF (AExtPrim fc _ p args) _ = do
        let prims : List String =
            ["prim__newIORef", "prim__readIORef", "prim__writeIORef", "prim__newArray",
             "prim__arrayGet", "prim__arraySet", "prim__getField", "prim__setField",
             "prim__os", "prim__codegen", "prim__onCollect", "prim__onCollectAny" ]
        -- CFStruct stubs are generated without a namespace prefix, so use pn.
        -- All other primitives match the support library's fully-qualified names.
        let cfstructPrims : List String = ["prim__getField", "prim__setField"]
        -- Previously threw InternalError for unknown primitives, aborting the
        -- compiler.  Now we log a warning and emit a runtime crash stub instead,
        -- consistent with how MkAForeign with no C/RefC binding is handled.
        let unknownPrim : Core String = do
                coreLift $ putStrLn $
                    "[refc] Warning: Unknown external primitive: " ++ cName p ++
                    ". A runtime crash stub will be emitted."
                let msg = cStringQuoted ("[refc] Unknown primitive called at runtime: " ++ show p)
                pure $ "idris2_crash((Value*)idris2_mkString((char*)" ++ msg ++ "))"
        case p of
            NS _ (UN (Basic pn)) =>
                if elem pn prims
                   then do
                       let callName = if elem pn cfstructPrims then pn else cName p
                       emit fc $ "// call to external primitive " ++ callName
                       env <- get EnvTracker
                       -- Keep this table in sync with prim.c/struct_support.c.
                       -- Containers in read/write/get/set are borrowed there;
                       -- payloads and registered finalizers are transferred.
                       let consuming : List Nat = case pn of
                             "prim__newIORef" => [1]
                             "prim__writeIORef" => [2]
                             "prim__newArray" => [1, 2]
                             "prim__arraySet" => [3]
                             "prim__onCollect" => [1, 2]
                             "prim__onCollectAny" => [0, 1]
                             "prim__getField" => [0, 3, 4]
                             "prim__setField" => [0, 3, 4, 6]
                             _ => []
                       let indexed : List (Nat, AVar) = zipWith MkPair [0 .. length args `minus` 1] args
                       let transferred : SortedSet AVar = fromList $
                             map (\(_, v) => v) $ filter (\(i, _) => elem i consuming) indexed
                       let shouldDrop = intersection env.owned $
                             difference (fromList args) transferred
                       let cargs = externalArgsToC env.owned consuming 0 args
                       let result = "extPrim_" ++ !(getNextCounter)
                       emit fc $ "Value *" ++ result ++ " = idris2_\{callName}(" ++ showSep ", " cargs ++ ");"
                       removeVars (map varName $ Prelude.toList shouldDrop)
                       pure result
                   else unknownPrim
            _ => unknownPrim

    cStatementsFromANF (AConCase fc sc alts mDef) tailPosition = do
        let sc' = varName sc
        switchReturnVar <- getNewVarThatWillNotBeFreedAtEndOfBlock
        emit fc "Value * \{switchReturnVar} = NULL;"
        env <- get EnvTracker
        _ <- foldlC (\els, (MkAConAlt name coninfo tag args body) => do
            let erased = coninfo == NIL || coninfo == NOTHING || coninfo == ZERO || coninfo == UNIT
            if erased then emit emptyFC "\{els}if (NULL == \{sc'} /* \{show name} \{show coninfo} */) {"
                else if coninfo == CONS || coninfo == JUST || coninfo == SUCC
                then emit emptyFC "\{els}if (NULL != \{sc'} /* \{show name} \{show coninfo} */) {"
                else do
                    case tag of
                        Nothing   => emit emptyFC "\{els}if (! strcmp(((Value_Constructor *)\{sc'})->name, idris2_constr_\{cName name})) {"
                        Just tag' => emit emptyFC "\{els}if (((Value_Constructor *)\{sc'})->tag == \{show tag'} /* \{show name} */) {"

            let conArgs = ALocal <$> args
            let ownedWithArgs = union (fromList conArgs) $ if erased then delete sc env.owned else env.owned
            let (shouldDrop, actualOwned) = dropUnusedOwnedVars ownedWithArgs (freeVariables body)
            let usedCons = usedConstructors body
            let (dropReuseCons, actualReuseMap) = dropUnusedReuseCons env.reuseMap usedCons
            increaseIndentation
            let headField = if coninfo == CONS then map varName (head' conArgs) else Nothing
            _ <- foldlC (\k, arg => do
                let field = varName (ALocal arg)
                if Just field == headField
                    then do
                        let used = if contains (ALocal arg) actualOwned then "1" else "0"
                        emit emptyFC "Value *\{field} = idris2_listHead(\{sc'}, \{used});"
                    else emit emptyFC "Value *\{field} = ((Value_Constructor*)\{sc'})->args[\{show k}];"
                pure (S k) ) 0 args
            (shouldDrop, actualReuseMap) <- addReuseConstructor env.reuseMap sc' name headField
                (varName <$> conArgs) usedCons shouldDrop actualReuseMap
            removeVars shouldDrop
            removeReuseConstructors dropReuseCons
            put EnvTracker ({owned := actualOwned, reuseMap := actualReuseMap} env)
            emit emptyFC "\{switchReturnVar} = \{!(cStatementsFromANF body tailPosition)};"
            decreaseIndentation
            pure "} else ") "" alts

        case mDef of
            Nothing => pure ()
            Just body => do
                emit emptyFC "} else {"
                concaseBody env switchReturnVar "" [] body tailPosition
        emit emptyFC "}"
        pure switchReturnVar

    cStatementsFromANF (AConstCase fc sc alts def) tailPosition = do
        let sc' = varName sc
        switchReturnVar <- getNewVarThatWillNotBeFreedAtEndOfBlock
        emit fc "Value *\{switchReturnVar} = NULL;"
        env <- get EnvTracker
        case integer_switch alts of
            True => do
                if bigint_switch alts
                   then do
                       _ <- foldlC (\els, (MkAConstAlt c body) => do
                           case c of
                               BI x =>
                                   if x >= -9223372036854775808 && x <= 9223372036854775807
                                       then emit emptyFC
                                           "\{els}if (idris2_integer_eq_int64(\{sc'}, \{showInt64Min (cast x)})) {"
                                       else emit emptyFC
                                           "\{els}if (idris2_integer_eq_literal(\{sc'}, \{cStringQuoted (show x)})) {"
                               _ => throw $ InternalError
                                   "[refc] bigint_switch True but non-BI constant in AConstCase"
                           concaseBody env switchReturnVar "" [] body tailPosition
                           pure "} else ") "" alts
                       pure ()
                   else do
                       tmpint <- getNewVarThatWillNotBeFreedAtEndOfBlock
                       case alts of
                           MkAConstAlt (B64 _) _ :: _ =>
                               emit emptyFC "uint64_t \{tmpint} = idris2_vp_to_Bits64(\{sc'});"
                           _ => emit emptyFC "int64_t \{tmpint} = idris2_extractInt(\{sc'});"
                       _ <- foldlC (\els, (MkAConstAlt c body) => do
                           emit emptyFC "\{els}if (\{tmpint} == \{const2Integer c 0}) {"
                           concaseBody env switchReturnVar "" [] body tailPosition
                           pure "} else ") "" alts
                       pure ()

            False => do
                -- Emit a one-shot tag guard before the comparison chain.
                -- If a compiler bug routes a value of the wrong type here the
                -- IDRIS2_REFC_VERIFY fires with the actual tag rather than
                -- producing undefined behaviour from the unchecked cast below.
                case alts of
                    (MkAConstAlt (Str _) _ :: _) =>
                        emit emptyFC $
                            "IDRIS2_REFC_VERIFY(((Value *)\{sc'})->header.tag == STRING_TAG," ++
                            " \"[refc] AConstCase: expected Value_String (STRING_TAG=%d)" ++
                            " but got tag %d\", STRING_TAG," ++
                            " (int)((Value *)\{sc'})->header.tag);"
                    (MkAConstAlt (Db _) _ :: _) =>
                        emit emptyFC $
                            "IDRIS2_REFC_VERIFY(((Value *)\{sc'})->header.tag == DOUBLE_TAG," ++
                            " \"[refc] AConstCase: expected Value_Double (DOUBLE_TAG=%d)" ++
                            " but got tag %d\", DOUBLE_TAG," ++
                            " (int)((Value *)\{sc'})->header.tag);"
                    _ => pure ()
                _ <- foldlC (\els, (MkAConstAlt c body) => do
                    case c of
                        Str x => emit emptyFC "\{els}if (! strcmp(\{cStringQuoted x}, ((Value_String *)\{sc'})->str)) {"
                        Db  x => emit emptyFC "\{els}if (((Value_Double *)\{sc'})->d == \{show x}) {"
                        x => throw $ InternalError "[refc] AConstCase : unsupported type. \{show fc} \{show x}"
                    concaseBody env switchReturnVar "" [] body tailPosition
                    pure "} else ") "" alts
                pure ()

        case def of
            Nothing => pure ()
            Just body => do
                emit emptyFC "} else {"
                concaseBody env switchReturnVar "" [] body tailPosition
        emit emptyFC "}"
        pure switchReturnVar

    cStatementsFromANF (APrimVal fc (I x)) tailPosition = cStatementsFromANF (APrimVal fc (I64 $ cast x)) tailPosition
    cStatementsFromANF (APrimVal fc c) _ = do
      constdefs <- get ConstDef
      case lookup c constdefs of
           Just cdef => pure "((Value*)&\{constantName cdef})" -- the constant already booked.
           Nothing => dyngen
     where
        orStagen : ConstDef -> Core String
        orStagen cdef = do -- booking the constant to generate later
            constdefs <- get ConstDef
            put ConstDef $ insert c cdef constdefs
            pure "((Value*)&\{constantName cdef})" -- the constant already booked.
        dyngen : Core String
        dyngen = case c of
            I x => if x >= 0 && x < 100
                then pure "(Value*)(&idris2_predefined_Int64[\{show x}])"
                else orStagen $ CDI64 $ cCleanString $ show x
            I8 x  => pure "idris2_mkInt8(INT8_C(\{show x}))"
            I16 x => pure "idris2_mkInt16(INT16_C(\{show x}))"
            I32 x => pure "idris2_mkInt32(INT32_C(\{show x}))"
            I64 x => if x >= 0 && x < 100
                then pure "(Value*)(&idris2_predefined_Int64[\{show x}])"
                else orStagen $ CDI64 $ cCleanString $ show x
            BI x => if x >= 0 && x < 100
                then pure "idris2_getPredefinedInteger(\{show x})"
                else pure "idris2_mkIntegerLiteral(\"\{show x}\")"
            B8 x  => pure "idris2_mkBits8(UINT8_C(\{show x}))"
            B16 x => pure "idris2_mkBits16(UINT16_C(\{show x}))"
            B32 x => pure "idris2_mkBits32(UINT32_C(\{show x}))"
            B64 x => if x >= 0 && x < 100
               then pure "(Value*)(&idris2_predefined_Bits64[\{show x}])"
               else orStagen $ CDB64 $ show x
            Db x => orStagen $ CDDb $ cCleanString $ show x
            Ch x  => pure "idris2_mkChar(\{escapeChar x})"
            Str _ => orStagen $ CDStr !(getNextCounter)
            PrT t => pure $ cPrimType t
            WorldVal => pure "(NULL /* World */)"

    cStatementsFromANF (AErased fc) _ = pure "NULL"
    -- ACrash carries the error message as a plain String (not an ANF expression).
    -- Previously this returned NULL, which silently discarded the message and
    -- caused a null-pointer dereference instead of a clean abort.
    cStatementsFromANF (ACrash fc x) _ =
        pure $ "idris2_crash((Value*)idris2_mkString((char*)\{cStringQuoted x}))"

addCommaToList : List String -> List String
addCommaToList [] = []
addCommaToList (x :: xs) = ("  " ++ x) :: map (", " ++) xs


getArgsNrList : List ty -> Nat -> List Nat
getArgsNrList [] _ = []
getArgsNrList (x :: xs) k = k :: getArgsNrList xs (S k)


-- -------------------------------------------------------------------------
-- CFStruct descriptor code generation
-- -------------------------------------------------------------------------

||| Collect all CFStruct types reachable from a CFType.
||| The returned map is (struct_name → field_list) for every unique struct.
collectCFStructs : CFType -> SortedMap String (List (String, CFType))
collectCFStructs (CFStruct n flds) =
    let inner = foldl (\m, (_, ft) => mergeWith const m (collectCFStructs ft))
                      (the (SortedMap String (List (String, CFType))) empty) flds
    in mergeWith const (singleton n flds) inner
collectCFStructs (CFIORes t)  = collectCFStructs t
collectCFStructs (CFFun a b)  = mergeWith const (collectCFStructs a) (collectCFStructs b)
collectCFStructs _            = empty

||| Map a CFType to its IDRIS2_FIELD_* enum constant (for struct descriptors).
cFieldKind : CFType -> String
cFieldKind CFInt         = "IDRIS2_FIELD_INT"
cFieldKind CFInt8        = "IDRIS2_FIELD_INT8"
cFieldKind CFInt16       = "IDRIS2_FIELD_INT16"
cFieldKind CFInt32       = "IDRIS2_FIELD_INT32"
cFieldKind CFInt64       = "IDRIS2_FIELD_INT64"
cFieldKind CFUnsigned8   = "IDRIS2_FIELD_BITS8"
cFieldKind CFUnsigned16  = "IDRIS2_FIELD_BITS16"
cFieldKind CFUnsigned32  = "IDRIS2_FIELD_BITS32"
cFieldKind CFUnsigned64  = "IDRIS2_FIELD_BITS64"
cFieldKind CFDouble      = "IDRIS2_FIELD_DOUBLE"
cFieldKind CFChar        = "IDRIS2_FIELD_CHAR"
cFieldKind CFString      = "IDRIS2_FIELD_STRING"
cFieldKind CFPtr         = "IDRIS2_FIELD_PTR"
cFieldKind CFGCPtr       = "IDRIS2_FIELD_PTR"
cFieldKind (CFStruct _ _) = "IDRIS2_FIELD_STRUCT"
cFieldKind _             = "IDRIS2_FIELD_PTR"  -- fallback for unusual types

||| Emit the static field-descriptor array and struct-descriptor for one struct.
||| Requires that the struct header has been #include-d already (for offsetof).
emitOneStructDescriptor
    : {auto oft : Ref OutfileText Output}
   -> {auto il  : Ref IndentLevel Nat}
   -> (name   : String)
   -> (fields : List (String, CFType))
   -> Core ()
emitOneStructDescriptor name flds = do
    let fvar = "idris2_struct_fields_" ++ name
    let dvar = "idris2_struct_desc_"   ++ name
    emit EmptyFC $ "static idris2_field_t " ++ fvar ++ "[] = {"
    for_ flds $ \(fn, ft) => do
        let nested = case ft of
                       CFStruct n _ => "\"" ++ n ++ "\""
                       _            => "NULL"
        emit EmptyFC $
            "  {\"" ++ fn ++ "\","
            ++ " offsetof(" ++ name ++ ", " ++ fn ++ "),"
            ++ " " ++ cFieldKind ft ++ ","
            ++ " " ++ nested ++ "},"
    emit EmptyFC "  {NULL, 0, 0, NULL}"
    emit EmptyFC "};"
    emit EmptyFC $ "static idris2_struct_t " ++ dvar ++ " = {"
    emit EmptyFC $
        "  \"" ++ name ++ "\","
        ++ " " ++ fvar ++ ","
        ++ " " ++ show (length flds) ++ ","
        ++ " sizeof(" ++ name ++ ")"
    emit EmptyFC "};"

||| Emit all struct descriptors and a struct-registration function.
||| In whole-program mode (`modular = False`) the function is named
||| `idris2_register_all_structs` and called explicitly from `main()`.
||| In modular mode (`modular = True`) a static
||| `__attribute__((constructor))` function is emitted instead so that
||| each translation unit self-registers its structs when loaded.
emitStructCode
    : {auto oft : Ref OutfileText Output}
   -> {auto il  : Ref IndentLevel Nat}
   -> {auto sd  : Ref StructDecls (SortedMap String (List (String, CFType)))}
   -> (modular : Bool)
   -> Core ()
emitStructCode modular = do
    structs <- get StructDecls
    let decls = SortedMap.toList structs
    emit EmptyFC "// --- struct descriptors (generated) ---"
    traverse_ (uncurry emitOneStructDescriptor) decls
    let fnDecl = if modular
                   then "__attribute__((constructor)) static void idris2_register_structs(void)"
                   else "static void idris2_register_all_structs(void)"
    emit EmptyFC $ fnDecl ++ " {"
    traverse_ (\(n, _) =>
        emit EmptyFC $ "  idris2_register_struct(&idris2_struct_desc_" ++ n ++ ");")
        decls
    emit EmptyFC "}"

-- -------------------------------------------------------------------------
-- CFFun (callback) trampoline code generation
-- -------------------------------------------------------------------------

||| Flatten a nested CFFun into (argTypes, retType, hasWorld).
||| hasWorld is True when the inner return is CFIORes, meaning the closure
||| expects an extra World argument that C callers don't pass.
flattenCFFun : CFType -> (List CFType, CFType, Bool)
flattenCFFun (CFFun CFWorld (CFIORes t)) = ([], t, True)
flattenCFFun (CFFun a b) =
    let (args, ret, hw) = flattenCFFun b
    in (a :: args, ret, hw)
flattenCFFun (CFIORes t) = ([], t, True)
flattenCFFun t           = ([], t, False)

||| Short type-name suffix used in generated trampoline identifiers.
cbSuffix : CFType -> String
cbSuffix CFUnit         = "void"
cbSuffix CFInt          = "i64"
cbSuffix CFInt8         = "i8"
cbSuffix CFInt16        = "i16"
cbSuffix CFInt32        = "i32"
cbSuffix CFInt64        = "i64"
cbSuffix CFUnsigned8    = "u8"
cbSuffix CFUnsigned16   = "u16"
cbSuffix CFUnsigned32   = "u32"
cbSuffix CFUnsigned64   = "u64"
cbSuffix CFDouble       = "f64"
cbSuffix CFChar         = "char"
cbSuffix CFString       = "str"
cbSuffix CFPtr          = "ptr"
cbSuffix CFGCPtr        = "ptr"
cbSuffix CFWorld        = "world"
cbSuffix (CFFun _ _)    = "ptr"
cbSuffix (CFIORes t)    = cbSuffix t
cbSuffix (CFStruct n _) = n
cbSuffix (CFUser n _)   = "ptr"
cbSuffix _              = "ptr"

||| Unique key for a callback signature: argSuffix1_..._argSuffixN_retSuffix.
cbKey : List CFType -> CFType -> Bool -> String
cbKey args ret hasWorld =
    fastConcat (intersperse "_" (map cbSuffix args)) ++ "_" ++ cbSuffix ret ++
    (if hasWorld then "_io" else "")

||| Collect the signature of a direct callback argument.
collectCFFuns : CFType -> SortedMap String (List CFType, CFType, Bool)
collectCFFuns ft@(CFFun _ _) =
    let (args, ret, hw) = flattenCFFun ft
     in singleton (cbKey args ret hw) (args, ret, hw)
collectCFFuns _ = empty

-- -------------------------------------------------------------------------

-- The checked C callback ABI passes scalar values, copied strings and
-- borrowed opaque pointers. Managed pointers and aggregates need another ABI.
callbackValue : CFType -> Bool
callbackValue CFInt = True
callbackValue CFInt8 = True
callbackValue CFInt16 = True
callbackValue CFInt32 = True
callbackValue CFInt64 = True
callbackValue CFUnsigned8 = True
callbackValue CFUnsigned16 = True
callbackValue CFUnsigned32 = True
callbackValue CFUnsigned64 = True
callbackValue CFDouble = True
callbackValue CFChar = True
callbackValue CFString = True
callbackValue CFPtr = True
callbackValue _ = False

callbackVoid : CFType -> Bool
callbackVoid CFUnit = True
callbackVoid CFWorld = True
callbackVoid _ = False

cTypeOfCFType : CFType -> String
cTypeOfCFType CFUnit          = "void"
cTypeOfCFType CFInt           = "int64_t"
cTypeOfCFType CFInt8          = "int8_t"
cTypeOfCFType CFInt16         = "int16_t"
cTypeOfCFType CFInt32         = "int32_t"
cTypeOfCFType CFInt64         = "int64_t"
cTypeOfCFType CFUnsigned8     = "uint8_t"
cTypeOfCFType CFUnsigned16    = "uint16_t"
cTypeOfCFType CFUnsigned32    = "uint32_t"
cTypeOfCFType CFUnsigned64    = "uint64_t"
cTypeOfCFType CFString        = "char *"
cTypeOfCFType CFDouble        = "double"
cTypeOfCFType CFChar          = "int"
cTypeOfCFType CFPtr           = "void *"
cTypeOfCFType CFGCPtr         = "void *"
cTypeOfCFType CFBuffer        = "void *"
cTypeOfCFType CFWorld         = "void *"
cTypeOfCFType (CFFun x y)     = "void *"
cTypeOfCFType (CFIORes x)     = "void *"
cTypeOfCFType (CFStruct x ys) = x ++ " *"
-- SAFETY: CFUser is passed as raw void*.  No boxing, tag-checking, or type
-- verification is performed at the FFI boundary.  The caller is responsible
-- for ensuring the C-side value and the Idris CFUser annotation are
-- compatible.  A type mismatch causes undefined behaviour.
cTypeOfCFType (CFUser x ys)   = "void *"
cTypeOfCFType n = assert_total $ idris_crash ("INTERNAL ERROR: Unknown FFI type in C backend: " ++ show n)

varNamesFromList : List ty -> Nat -> List String
varNamesFromList str k = map (("var_" ++) . show) (getArgsNrList str k)

createFFIArgList : List CFType
                -> Core $ List (String, String, CFType)
createFFIArgList cftypeList = do
    let sList = map cTypeOfCFType cftypeList
    let varList = varNamesFromList cftypeList 1
    pure $ zip3 sList varList cftypeList

emitFDef : {auto oft : Ref OutfileText Output}
        -> {auto il : Ref IndentLevel Nat}
        -> (funcName:Name)
        -> (arglist:List (String, String, CFType))
        -> Core ()
emitFDef funcName [] = emit EmptyFC $ "Value *" ++ cName funcName ++ "(void)"
emitFDef funcName ((varType, varName, varCFType) :: xs) = do
    emit EmptyFC $ "Value *" ++ cName funcName
    emit EmptyFC "("
    increaseIndentation
    emit EmptyFC $ "  Value *" ++ varName
    traverse_ (\(varType, varName, varCFType) => emit EmptyFC $ ", Value *" ++ varName) xs
    decreaseIndentation
    emit EmptyFC ")"

-- Generic C parameter or RefC specific parameter
data CLang = CLangC | CLangRefC

extractValue : (cLang : CLang) -> (cfType:CFType) -> (varName:String) -> String
extractValue _ CFUnit           varName = "NULL"
extractValue _ CFInt            varName = "(idris2_vp_to_Int64(" ++ varName ++ "))"
extractValue _ CFInt8           varName = "(idris2_vp_to_Int8(" ++ varName ++ "))"
extractValue _ CFInt16          varName = "(idris2_vp_to_Int16(" ++ varName ++ "))"
extractValue _ CFInt32          varName = "(idris2_vp_to_Int32(" ++ varName ++ "))"
extractValue _ CFInt64          varName = "(idris2_vp_to_Int64(" ++ varName ++ "))"
extractValue _ CFUnsigned8      varName = "(idris2_vp_to_Bits8(" ++ varName ++ "))"
extractValue _ CFUnsigned16     varName = "(idris2_vp_to_Bits16(" ++ varName ++ "))"
extractValue _ CFUnsigned32     varName = "(idris2_vp_to_Bits32(" ++ varName ++ "))"
extractValue _ CFUnsigned64     varName = "(idris2_vp_to_Bits64(" ++ varName ++ "))"
extractValue _ CFString         varName = "((Value_String*)" ++ varName ++ ")->str"
extractValue _ CFDouble         varName = "(idris2_vp_to_Double(" ++ varName ++ "))"
extractValue _ CFChar           varName = "(idris2_vp_to_Char(" ++ varName ++ "))"
extractValue _ CFPtr            varName = "((Value_Pointer*)" ++ varName ++ ")->p"
extractValue _ CFGCPtr          varName = "((Value_GCPointer*)" ++ varName ++ ")->p->p"
extractValue CLangC    CFBuffer varName = "((Value_Buffer*)" ++ varName ++ ")->buffer->data"
extractValue CLangRefC CFBuffer varName = "((Value_Buffer*)" ++ varName ++ ")->buffer"
extractValue _ CFWorld          _       = "(Value *)NULL"
extractValue CLangRefC (CFFun _ _) varName = "(Value_Closure *)(" ++ varName ++ ")"
extractValue _ (CFFun _ _)     _       = "NULL"
extractValue c (CFIORes x)      varName = extractValue c x varName
extractValue _ (CFStruct x xs)  varName = "((Value_Pointer*)" ++ varName ++ ")->p"
-- not really total but this way this internal error does not contaminate everything else
-- SAFETY: CFUser is identity-passed as Value* with no boxing or tag check.
-- Type correctness is the caller's responsibility (see cTypeOfCFType CFUser).
extractValue _ (CFUser x xs)    varName = "(Value*)" ++ varName
extractValue _ n _ = assert_total $ idris_crash ("INTERNAL ERROR: Unknown FFI type in C backend: " ++ show n)

packCFType : (cfType:CFType) -> (varName:String) -> String
packCFType CFUnit          varName = "((Value *)NULL)"
packCFType CFInt           varName = "idris2_mkInt64(" ++ varName ++ ")"
packCFType CFInt8          varName = "idris2_mkInt8(" ++ varName ++ ")"
packCFType CFInt16         varName = "idris2_mkInt16(" ++ varName ++ ")"
packCFType CFInt32         varName = "idris2_mkInt32(" ++ varName ++ ")"
packCFType CFInt64         varName = "idris2_mkInt64(" ++ varName ++ ")"
packCFType CFUnsigned64    varName = "idris2_mkBits64(" ++ varName ++ ")"
packCFType CFUnsigned32    varName = "idris2_mkBits32(" ++ varName ++ ")"
packCFType CFUnsigned16    varName = "idris2_mkBits16(" ++ varName ++ ")"
packCFType CFUnsigned8     varName = "idris2_mkBits8(" ++ varName ++ ")"
packCFType CFString        varName = "idris2_mkString(" ++ varName ++ ")"
packCFType CFDouble        varName = "idris2_mkDouble(" ++ varName ++ ")"
packCFType CFChar          varName = "idris2_mkChar(" ++ varName ++ ")"
packCFType CFPtr           varName = "idris2_makePointer(" ++ varName ++ ")"
packCFType CFGCPtr         varName = "idris2_makePointer(" ++ varName ++ ")"
packCFType CFBuffer        varName = "idris2_makeBuffer(" ++ varName ++ ")"
packCFType CFWorld         _       = "(Value *)NULL"
packCFType (CFFun x y)     varName = "idris2_makePointer((void *)" ++ varName ++ ")"
packCFType (CFIORes x)     varName = packCFType x varName
packCFType (CFStruct x xs) varName = "idris2_makePointer(" ++ varName ++ ")"
-- SAFETY: CFUser is identity-passed with no boxing.  See extractValue CFUser.
packCFType (CFUser x xs)   varName = varName
packCFType n _ = assert_total $ idris_crash ("INTERNAL ERROR: Unknown FFI type in C backend: " ++ show n)

-- -------------------------------------------------------------------------
-- CFFun trampoline emitters (placed after cTypeOfCFType/extractValue/packCFType)
-- -------------------------------------------------------------------------

||| Emit the static TLS closure slot, trampoline function, and maker for one
||| callback signature.  `key` is used in all generated names.
emitOneCallback
    : {auto oft : Ref OutfileText Output}
   -> {auto il  : Ref IndentLevel Nat}
   -> (key      : String)
   -> (args     : List CFType)
   -> (ret      : CFType)
   -> (hasWorld : Bool)
   -> Core ()
emitOneCallback key args ret hasWorld = do
    let handlerFn = "idris2_cb_handler_" ++ key
    let argtypesV = "idris2_cb_argtypes_" ++ key
    let cifV      = "idris2_cb_cif_"      ++ key
    let prepareFn = "idris2_prepare_cb_" ++ key
    let cifReadyV = "idris2_cb_cif_ready_" ++ key
    let makerFn   = "idris2_make_cb_"     ++ key
    let isVoidRet = case ret of { CFUnit => True; CFWorld => True; _ => False }
    let retCType  = if isVoidRet then "void" else cTypeOfCFType ret
    let indexedArgs = zipWith MkPair [0 .. length args `minus` 1] args
    let n = length args
    let fpArgsStr = if null args then "void" else showSep ", " (map cTypeOfCFType args)

    emit EmptyFC "#if IDRIS2_HAS_FFI"

    -- (1) libffi handler: called by libffi when the C caller invokes the closure.
    -- _args[i] is a void* pointing to the i-th argument value.
    -- _user_data is the Idris closure pointer.
    emit EmptyFC $ "static void " ++ handlerFn
               ++ "(ffi_cif *_cif, void *_ret, void **_args, void *_user_data) {"
    emit EmptyFC "  idris2_callback_scope *_scope = _user_data;"
    emit EmptyFC $ "  IDRIS2_REFC_VERIFY(_scope->owner == &idris2_callback_thread, "
               ++ "\"RefC callbacks must run on the thread that passed them to C\");"
    emit EmptyFC "  idris2_safepoint_poll();"
    emit EmptyFC "  Value *_clo = _scope->closure;"
    let emitResult : String -> Core () = \value => do
          unless isVoidRet $
            emit EmptyFC $ "  *((" ++ retCType ++ "*)_ret) = " ++ extractResult ret value ++ ";"
          emit EmptyFC $ "  idris2_removeReference(" ++ value ++ ");"
    case indexedArgs of
      [] => do
        emit EmptyFC "  Value *_v0 = idris2_apply_closure(idris2_newReference(_clo), NULL);"
        emitResult "_v0"
      ((i0, t0) :: rest) => do
        emit EmptyFC $ "  Value *_v0 = idris2_apply_closure(idris2_newReference(_clo), "
                     ++ packFromPtr t0 0 ++ ");"
        _ <- foldlC (\_, (i, t) => do
                emit EmptyFC $ "  Value *_v" ++ show i ++ " = idris2_apply_closure(_v"
                             ++ show (minus i 1) ++ ", " ++ packFromPtr t i ++ ");"
                pure ()
              ) () rest
        let lastV = "_v" ++ show (minus n 1)
        if hasWorld
          then do emit EmptyFC $ "  Value *_vw = idris2_apply_closure(" ++ lastV ++ ", NULL);"
                  emitResult "_vw"
          else emitResult lastV
    emit EmptyFC "}"

    -- (2) Static libffi CIF for this signature (initialised once, then reused).
    let ffiArgtypes = map ffiType args
    emit EmptyFC $ "static ffi_type *" ++ argtypesV ++ "[] = {"
                ++ showSep ", " ffiArgtypes ++ ", NULL};"
    emit EmptyFC $ "static ffi_cif " ++ cifV ++ ";"
    emit EmptyFC $ "static void " ++ prepareFn ++ "(void) {"
    emit EmptyFC $ "  IDRIS2_REFC_VERIFY(ffi_prep_cif(&" ++ cifV ++ ", FFI_DEFAULT_ABI, "
                ++ show n ++ ", " ++ ffiType ret ++ ", " ++ argtypesV
                ++ ") == FFI_OK, \"RefC could not prepare callback signature\");"
    emit EmptyFC "}"
    emit EmptyFC "#ifndef IDRIS2_NO_THREADS"
    emit EmptyFC $ "static pthread_once_t " ++ cifReadyV ++ " = PTHREAD_ONCE_INIT;"
    emit EmptyFC "#else"
    emit EmptyFC $ "static int " ++ cifReadyV ++ " = 0;"
    emit EmptyFC "#endif"

    -- One trampoline per callback argument. Its context and captured value
    -- are borrowed from the enclosing C call and are released on return.
    emit EmptyFC $ "static " ++ retCType ++ " (*" ++ makerFn
                ++ "(idris2_callback_scope *_scope, Value *_clo))(" ++ fpArgsStr ++ ") {"
    emit EmptyFC "#ifndef IDRIS2_NO_THREADS"
    emit EmptyFC $ "  IDRIS2_REFC_VERIFY(pthread_once(&" ++ cifReadyV ++ ", " ++ prepareFn
                ++ ") == 0, \"RefC could not initialize callback signature\");"
    emit EmptyFC "#else"
    emit EmptyFC $ "  if (!" ++ cifReadyV ++ ") { " ++ prepareFn ++ "(); " ++ cifReadyV ++ " = 1; }"
    emit EmptyFC "#endif"
    emit EmptyFC   "  void *_fn_ptr = NULL;"
    emit EmptyFC   "  idris2_lock_callback_allocator();"
    emit EmptyFC   "  ffi_closure *_fc = ffi_closure_alloc(sizeof(ffi_closure), &_fn_ptr);"
    emit EmptyFC   "  IDRIS2_REFC_VERIFY(_fc && _fn_ptr, \"RefC could not allocate callback trampoline\");"
    emit EmptyFC   "  _scope->allocation = _fc;"
    emit EmptyFC   "  _scope->closure = _clo;"
    emit EmptyFC   "  _scope->owner = &idris2_callback_thread;"
    emit EmptyFC $ "  ffi_status _status = ffi_prep_closure_loc(_fc, &" ++ cifV ++ ", "
                ++ handlerFn ++ ", _scope, _fn_ptr);"
    emit EmptyFC   "  idris2_unlock_callback_allocator();"
    emit EmptyFC   "  IDRIS2_REFC_VERIFY(_status == FFI_OK, \"RefC could not prepare callback trampoline\");"
    emit EmptyFC $ "  return (" ++ retCType ++ " (*)(" ++ fpArgsStr ++ "))_fn_ptr;"
    emit EmptyFC "}"

    emit EmptyFC "#else"

    -- Fallback: libffi is not available.  The maker compiles fine but aborts at
    -- runtime if a CFFun callback is actually invoked.  Programs that only use
    -- "RefC:" bindings (which pass Value_Closure* directly) are unaffected.
    emit EmptyFC $ "static " ++ retCType ++ " (*" ++ makerFn
                ++ "(idris2_callback_scope *_scope, Value *_clo))(" ++ fpArgsStr ++ ") {"
    emit EmptyFC   "  (void)_scope;"
    emit EmptyFC   "  (void)_clo;"
    emit EmptyFC   "  idris2_missing_ffi();"
    emit EmptyFC   "  return NULL;"
    emit EmptyFC   "}"

    emit EmptyFC "#endif"
  where
    -- Pack a C arg (passed as void* in libffi) into a Value*
    packFromPtr : CFType -> Nat -> String
    packFromPtr CFInt        i = "idris2_mkInt64(*(int64_t *)_args["  ++ show i ++ "])"
    packFromPtr CFInt8       i = "idris2_mkInt8(*(int8_t *)_args["    ++ show i ++ "])"
    packFromPtr CFInt16      i = "idris2_mkInt16(*(int16_t *)_args["  ++ show i ++ "])"
    packFromPtr CFInt32      i = "idris2_mkInt32(*(int32_t *)_args["  ++ show i ++ "])"
    packFromPtr CFInt64      i = "idris2_mkInt64(*(int64_t *)_args["  ++ show i ++ "])"
    packFromPtr CFUnsigned8  i = "idris2_mkBits8(*(uint8_t *)_args["  ++ show i ++ "])"
    packFromPtr CFUnsigned16 i = "idris2_mkBits16(*(uint16_t *)_args[" ++ show i ++ "])"
    packFromPtr CFUnsigned32 i = "idris2_mkBits32(*(uint32_t *)_args[" ++ show i ++ "])"
    packFromPtr CFUnsigned64 i = "idris2_mkBits64(*(uint64_t *)_args[" ++ show i ++ "])"
    packFromPtr CFDouble     i = "idris2_mkDouble(*(double *)_args["   ++ show i ++ "])"
    packFromPtr CFChar       i = "idris2_mkChar(*(int *)_args["        ++ show i ++ "])"
    packFromPtr CFString     i = "(Value *)idris2_mkString(*(char **)_args[" ++ show i ++ "])"
    packFromPtr CFPtr        i = "(Value *)idris2_makePointer(*(void **)_args["  ++ show i ++ "])"
    packFromPtr CFGCPtr      i = "(Value *)idris2_makePointer(*(void **)_args["  ++ show i ++ "])"
    packFromPtr _            i = "(Value *)*(void **)_args["            ++ show i ++ "]"

    extractResult : CFType -> String -> String
    extractResult CFInt        v = "idris2_vp_to_Int64("  ++ v ++ ")"
    extractResult CFInt8       v = "idris2_vp_to_Int8("   ++ v ++ ")"
    extractResult CFInt16      v = "idris2_vp_to_Int16("  ++ v ++ ")"
    extractResult CFInt32      v = "idris2_vp_to_Int32("  ++ v ++ ")"
    extractResult CFInt64      v = "idris2_vp_to_Int64("  ++ v ++ ")"
    extractResult CFUnsigned8  v = "idris2_vp_to_Bits8("  ++ v ++ ")"
    extractResult CFUnsigned16 v = "idris2_vp_to_Bits16(" ++ v ++ ")"
    extractResult CFUnsigned32 v = "idris2_vp_to_Bits32(" ++ v ++ ")"
    extractResult CFUnsigned64 v = "idris2_vp_to_Bits64(" ++ v ++ ")"
    extractResult CFDouble     v = "idris2_vp_to_Double(" ++ v ++ ")"
    extractResult CFChar       v = "idris2_vp_to_Char("   ++ v ++ ")"
    extractResult CFString     v = "idris2_callback_copy_string(((Value_String *)" ++ v ++ ")->str)"
    extractResult CFPtr        v = "((Value_Pointer *)"   ++ v ++ ")->p"
    extractResult _            v = "(intptr_t)"           ++ v

    -- Map CFType to the libffi ffi_type pointer expression
    ffiType : CFType -> String
    ffiType CFUnit        = "&ffi_type_void"
    ffiType CFInt         = "&ffi_type_sint64"
    ffiType CFInt8        = "&ffi_type_sint8"
    ffiType CFInt16       = "&ffi_type_sint16"
    ffiType CFInt32       = "&ffi_type_sint32"
    ffiType CFInt64       = "&ffi_type_sint64"
    ffiType CFUnsigned8   = "&ffi_type_uint8"
    ffiType CFUnsigned16  = "&ffi_type_uint16"
    ffiType CFUnsigned32  = "&ffi_type_uint32"
    ffiType CFUnsigned64  = "&ffi_type_uint64"
    ffiType CFDouble      = "&ffi_type_double"
    ffiType CFChar        = "&ffi_type_sint32"
    ffiType CFWorld       = "&ffi_type_void"
    ffiType _             = "&ffi_type_pointer"

||| Emit all callback trampolines and add their forward declarations to the
||| FunctionDefinitions header so callers see the declaration before the body.
emitCallbackCode
    : {auto oft : Ref OutfileText Output}
   -> {auto il  : Ref IndentLevel Nat}
   -> {auto h   : Ref HeaderFiles (SortedSet String)}
   -> {auto f   : Ref FunctionDefinitions (List String)}
   -> {auto cb  : Ref CallbackDecls (SortedMap String (List CFType, CFType, Bool))}
   -> Core ()
emitCallbackCode = do
    entries <- SortedMap.toList <$> get CallbackDecls
    unless (null entries) $ do
        emit EmptyFC "// --- callback trampolines (requires libffi when IDRIS2_HAS_FFI=1, stubs otherwise) ---"
        traverse_ (\(key, (args, ret, hw)) => do
            -- Forward-declare the maker so FFI wrappers (emitted before the trampolines)
            -- can call it without an implicit declaration.
            let isVoidRet = case ret of { CFUnit => True; CFWorld => True; _ => False }
            let retCType  = if isVoidRet then "void" else cTypeOfCFType ret
            let fpArgsStr = if null args then "void" else showSep ", " (map cTypeOfCFType args)
            let makerFn   = "idris2_make_cb_" ++ key
            let fwdDecl = "static " ++ retCType ++ " (*" ++ makerFn ++ "(idris2_callback_scope *, Value *))(" ++ fpArgsStr ++ ");\n"
            update FunctionDefinitions (fwdDecl ::)
            emitOneCallback key args ret hw
          ) entries
        -- Prepend after the forward declarations so the type is visible first.
        update FunctionDefinitions $ \ds => """
            #if defined(IDRIS2_NO_FFI)
            #define IDRIS2_HAS_FFI 0
            #elif __has_include(<ffi.h>)
            #include <ffi.h>
            #define IDRIS2_HAS_FFI 1
            #elif __has_include(<ffi/ffi.h>)
            #include <ffi/ffi.h>
            #define IDRIS2_HAS_FFI 1
            #else
            #define IDRIS2_HAS_FFI 0
            #endif

            typedef struct {
              void *allocation;
              Value *closure;
              const void *owner;
            } idris2_callback_scope;

            #if IDRIS2_HAS_FFI
            #ifndef IDRIS2_NO_THREADS
            #include <pthread.h>
            #endif
            static _Thread_local int idris2_callback_thread;
            #endif

            static inline void idris2_release_callback(idris2_callback_scope *scope) {
            #if IDRIS2_HAS_FFI
              idris2_lock_callback_allocator();
              ffi_closure_free(scope->allocation);
              idris2_unlock_callback_allocator();
            #else
              (void)scope;
            #endif
            }

            static inline char *idris2_callback_copy_string(const char *src) {
              size_t bytes = strlen(src) + 1;
              char *copy = malloc(bytes);
              IDRIS2_REFC_VERIFY(copy, "RefC could not copy callback string result");
              memcpy(copy, src, bytes);
              return copy;
            }

            """ :: ds


discardLastArgument : List ty -> List ty
discardLastArgument [] = []
discardLastArgument xs@(_ :: _) = init xs

-- Emit just the static `_refc_unimplemented` helper function (used in the
-- `_ =>` fallback case where the full Value*-wrapper is emitted separately).
additionalFFIHelper : Name -> List CFType -> CFType -> String
additionalFFIHelper name argTypes (CFIORes retType) = additionalFFIHelper name (discardLastArgument argTypes) retType
additionalFFIHelper name argTypes retType =
    -- Give each parameter a name (_p0, _p1, …) so the definition is valid C99.
    let params = map (\(i, t) => cTypeOfCFType t ++ " _p" ++ show i)
                     (zipWith MkPair [0 .. length argTypes `minus` 1] argTypes)
    in "static " ++ cTypeOfCFType retType ++
       " " ++ cName name ++ "_refc_unimplemented(" ++
       (concat $ intersperse ", " params) ++ ") {\n" ++
       "  fprintf(stderr, \"ERROR: FFI function not implemented for the RefC backend:\\n" ++
       "  %s\\n(Add a \\\"C:\\\" or \\\"RefC:\\\" %%foreign binding.)\\n\", \"" ++
       show name ++ "\");\n" ++
       "  exit(1);\n}\n"

-- Emit the static helper plus a function pointer that can be called by name
-- (used for non-standard FFI langs like "scheme:" where the generated wrapper
-- calls `cName fctName` directly).
additionalFFIStub : Name -> List CFType -> CFType -> String
additionalFFIStub name argTypes (CFIORes retType) = additionalFFIStub name (discardLastArgument argTypes) retType
additionalFFIStub name argTypes retType =
    additionalFFIHelper name argTypes retType ++
    cTypeOfCFType retType ++
    " (*" ++ cName name ++ ")(" ++
    (concat $ intersperse ", " $ map cTypeOfCFType argTypes) ++ ") = (void*)" ++ cName name ++ "_refc_unimplemented;\n"

-- Only emit a scalar worker after all paths have been checked. The boxed
-- wrapper remains the public ABI, including for closures and indirect calls.
-- IntegerLiteral is compile-time only: it has no C local and exists to fold
-- cast-Integer-Int of a literal (how `fromInteger` on an Int literal arrives).
data ScalarRep = Number PrimType | Predicate | BorrowedBuffer | ErasedWorld | IntegerLiteral Integer

Eq ScalarRep where
    Number a == Number b = a == b
    Predicate == Predicate = True
    BorrowedBuffer == BorrowedBuffer = True
    ErasedWorld == ErasedWorld = True
    IntegerLiteral a == IntegerLiteral b = a == b
    _ == _ = False

nativeType : PrimType -> Maybe String
nativeType IntType = Just "int64_t"
nativeType Int8Type = Just "int8_t"
nativeType Int16Type = Just "int16_t"
nativeType Int32Type = Just "int32_t"
nativeType Int64Type = Just "int64_t"
nativeType Bits8Type = Just "uint8_t"
nativeType Bits16Type = Just "uint16_t"
nativeType Bits32Type = Just "uint32_t"
nativeType Bits64Type = Just "uint64_t"
nativeType CharType = Just "uint32_t"
nativeType DoubleType = Just "double"
nativeType _ = Nothing

scalarType : ScalarRep -> Maybe String
scalarType (Number ty) = nativeType ty
scalarType Predicate = Just "int"
scalarType BorrowedBuffer = Just "void *"
scalarType ErasedWorld = Just "void *"
scalarType (IntegerLiteral _) = Nothing

scalarConstant : Constant -> Maybe (ScalarRep, String)
scalarConstant c = do
    ty <- primType c
    _ <- nativeType ty
    case c of
        Db _ => Nothing
        _ => Just (Number ty, const2Integer c 0)

scalarComparison : PrimFn 2 -> Maybe (PrimType, String)
scalarComparison (EQ ty) = Just (ty, "==")
scalarComparison (LT ty) = Just (ty, "<")
scalarComparison (LTE ty) = Just (ty, "<=")
scalarComparison (GTE ty) = Just (ty, ">=")
scalarComparison (GT ty) = Just (ty, ">")
scalarComparison _ = Nothing

signedIntType : PrimType -> Bool
signedIntType IntType = True
signedIntType Int8Type = True
signedIntType Int16Type = True
signedIntType Int32Type = True
signedIntType Int64Type = True
signedIntType _ = False

scalarArithmetic : PrimFn 2 -> Maybe (PrimType, String)
scalarArithmetic (Add ty) = Just (ty, "+")
scalarArithmetic (Sub ty) = Just (ty, "-")
scalarArithmetic (Mul ty) = Just (ty, "*")
scalarArithmetic (BAnd ty) = Just (ty, "&")
scalarArithmetic (BOr ty) = Just (ty, "|")
scalarArithmetic (BXOr ty) = Just (ty, "^")
-- Euclidean division, as in idris2_div_Int64/idris2_mod_Int64; see scalarBinary.
scalarArithmetic (Div ty) = if signedIntType ty then Just (ty, "div") else Nothing
scalarArithmetic (Mod ty) = if signedIntType ty then Just (ty, "mod") else Nothing
scalarArithmetic _ = Nothing

unsignedScalar : PrimType -> Bool
unsignedScalar Bits8Type = True
unsignedScalar Bits16Type = True
unsignedScalar Bits32Type = True
unsignedScalar Bits64Type = True
unsignedScalar _ = False

scalarCast : PrimType -> PrimType -> Maybe String
scalarCast from to =
    if unsignedScalar to && (unsignedScalar from || from == IntType)
        then nativeType to
        else Nothing

signedWidth : PrimType -> Maybe Nat
signedWidth IntType = Just 64
signedWidth Int8Type = Just 8
signedWidth Int16Type = Just 16
signedWidth Int32Type = Just 32
signedWidth Int64Type = Just 64
signedWidth _ = Nothing

scalarBinary : PrimType -> String -> String -> String -> Maybe String
scalarBinary ty op x y = do
    ct <- nativeType ty
    if op == "div" || op == "mod"
      then Just "((\{ct})idris2_scalar_\{op}_i64((int64_t)\{x}, (int64_t)\{y}))"
      else if ty == DoubleType
        then if op == "+" || op == "-" || op == "*" then Just "(\{x} \{op} \{y})" else Nothing
        else if ty == CharType then Nothing else
            let bits = "((uint64_t)\{x} \{op} (uint64_t)\{y})" in
            case signedWidth ty of
                Just width => Just "((\{ct})idris2_signed_bits(\{bits}, \{show width}))"
                Nothing => Just "((\{ct})\{bits})"

-- Verify the resolved method's body. A user definition with the same name
-- or operator spelling does not qualify unless it computes this exact test.
comparisonBody : ANFDef -> Maybe (PrimType, String)
comparisonBody (MkAFun [a, b] (ALet _ result (AOp _ Nothing op [ALocal x, ALocal y])
    (AConstCase _ (ALocal scrutinee) [MkAConstAlt zero (APrimVal _ no)]
        (Just (APrimVal _ yes))))) =
    if a == x && b == y && result == scrutinee &&
       show zero == "0" && show no == "0" && show yes == "1"
        then do
            result@(ty, _) <- scalarComparison op
            _ <- nativeType ty
            Just result
        else Nothing
comparisonBody _ = Nothing

record ScalarPlan where
    constructor MkScalarPlan
    rep : ScalarRep
    -- A destination is a local assignment, or Nothing for a function return.
    emitTo : Maybe String -> List String

scalarValue : ScalarRep -> String -> ScalarPlan
scalarValue rep value = MkScalarPlan rep $ \to => case to of
    Just dest => ["\{dest} = \{value};"]
    Nothing => ["return \{value};"]

scalarLocal : SortedMap Int ScalarRep -> AVar -> Maybe (ScalarRep, String)
scalarLocal env (ALocal i) = do
    ty <- lookup i env
    Just (ty, varName (ALocal i))
scalarLocal _ ANull = Nothing

scalarOperand : SortedMap Int ScalarRep -> PrimType -> AVar -> Maybe String
scalarOperand env ty v = do
    (rep, name) <- scalarLocal env v
    if rep == Number ty then Just name else Nothing

caseLiteral : ScalarRep -> Constant -> Maybe String
caseLiteral Predicate c =
    case show c of
        "0" => Just "0"
        "1" => Just "1"
        _ => Nothing
caseLiteral rep c = do
    (actual, text) <- scalarConstant c
    if actual == rep then Just text else Nothing

scalarPlan : SortedMap Name (PrimType, String) -> SortedMap Name (PrimType, Nat) -> Name -> List Int -> PrimType
          -> SortedMap Int ScalarRep -> ANF -> Maybe ScalarPlan
scalarPlan comparisons workers self params ty env (AV _ v) = do
    (rep, name) <- scalarLocal env v
    Just (scalarValue rep name)
scalarPlan comparisons workers self params ty env (APrimVal _ c) = do
    (rep, value) <- scalarConstant c
    Just (scalarValue rep value)
scalarPlan _ _ _ _ _ env (AOp _ Nothing (Cast IntegerType IntType) [ALocal i]) = do
    IntegerLiteral n <- lookup i env | _ => Nothing
    if n < -9223372036854775808 || n > 9223372036854775807 then Nothing else
        Just (scalarValue (Number IntType)
                 (if n == -9223372036854775808 then "(-9223372036854775807 - 1)" else show n))
scalarPlan _ _ _ _ _ env (AOp _ Nothing (Cast from to) [x]) = do
    ct <- scalarCast from to
    operand <- scalarOperand env from x
    Just (scalarValue (Number to) "((\{ct})\{operand})")
scalarPlan _ _ _ _ _ env (AOp _ Nothing (ShiftR Bits64Type) [x, y]) = do
    operand <- scalarOperand env Bits64Type x
    count <- scalarOperand env Bits64Type y
    Just (scalarValue (Number Bits64Type)
             "(\{count} < 64 ? \{operand} >> \{count} : UINT64_C(0))")
scalarPlan comparisons workers self params ty env (AOp _ Nothing op [x, y]) =
    case scalarComparison op of
        Just (operand, symbol) => do
            left <- scalarOperand env operand x
            right <- scalarOperand env operand y
            Just (scalarValue Predicate "(\{left} \{symbol} \{right})")
        Nothing => do
            (operand, symbol) <- scalarArithmetic op
            left <- scalarOperand env operand x
            right <- scalarOperand env operand y
            expr <- scalarBinary operand symbol left right
            Just (scalarValue (Number operand) expr)
scalarPlan comparisons workers self params ty env (AAppName _ Nothing name args) =
    if name == self && length args == length params then do
        values <- traverse (\(i, arg) => do
            expected <- lookup i env
            (actual, value) <- scalarLocal env arg
            ct <- scalarType expected
            let canChange = case expected of
                    Number _ => True
                    _ => False
            if actual == expected && (canChange || arg == ALocal i)
                then Just (i, ct, value)
                else Nothing) (zip params args)
        let worker = "__idris2_refc_scalar_" ++ cName self
        Just $ MkScalarPlan (Number ty) $ \dest => case dest of
            Just target => ["\{target} = \{worker}(\{showSep ", " (map (\(_, _, v) => v) values)});"]
            Nothing =>
                map (\(i, ct, v) => "\{ct} next_\{show i} = \{v};") values ++
                map (\(i, _, _) => "\{varName (ALocal i)} = next_\{show i};") values ++ ["continue;"]
    else
        let native = do
                (operand, arity) <- lookup name workers
                if arity /= length args then Nothing else do
                    values <- traverse (scalarOperand env operand) args
                    Just (scalarValue (Number operand)
                        ("__idris2_refc_scalar_" ++ cName name ++ "(" ++ showSep ", " values ++ ")"))
            comparison = case args of
                [x, y] => do
                    (operand, symbol) <- lookup name comparisons
                    left <- scalarOperand env operand x
                    right <- scalarOperand env operand y
                    Just (scalarValue Predicate "(\{left} \{symbol} \{right})")
                _ => Nothing in
            comparison <|> native
scalarPlan _ workers _ _ _
    env (AExtPrim _ Nothing (DN "refcFixedSchemaScalar" worker)
                   (buffer :: offset :: fallback :: world :: captures)) = do
    (BorrowedBuffer, bytes) <- scalarLocal env buffer | _ => Nothing
    case world of
         ANull => Just ()
         _ => do
             (ErasedWorld, _) <- scalarLocal env world | _ => Nothing
             Just ()
    start <- scalarOperand env IntType offset
    otherwise <- scalarOperand env Bits64Type fallback
    scalars <- traverse (scalarOperand env Bits64Type) captures
    if lookup worker workers /= Just (Bits64Type, length captures + 2) then Nothing else
        Just $ MkScalarPlan (Number Bits64Type) $ \dest =>
            let output = maybe ("return " ++) (\out => ((out ++ " = ") ++)) dest
                call = "__idris2_refc_scalar_\{cName worker}(\{showSep ", " (scalars ++ ["first", "second"])})" in
            ["if (idris2_fixedBufferFits(\{bytes}, \{start}, 16)) {",
             "    uint64_t first = idris2_getDenseBits64(\{bytes}, \{start});",
             "    uint64_t second = idris2_getDenseBits64(\{bytes}, \{start} + 8);",
             "    \{output call};",
             "} else {",
             "    \{output otherwise};",
             "}"]
scalarPlan comparisons workers self params ty env (ALet _ i (APrimVal _ (BI n)) body) =
    scalarPlan comparisons workers self params ty (insert i (IntegerLiteral n) env) body
-- A diverging default (an unhandled case such as division by zero) takes the
-- function's result type; it never produces a value.
scalarPlan _ _ _ _ ty env (ALet _ i (APrimVal _ (Str msg)) (AOp _ Nothing Crash [_, ALocal j])) =
    if i /= j then Nothing else
        Just $ MkScalarPlan (Number ty) $ \_ =>
            ["idris2_crash((Value*)idris2_mkString((char*)\{cStringQuoted msg}));", "IDRIS2_ABORT();"]
scalarPlan comparisons workers self params ty env (ALet _ i value body) = do
    v <- scalarPlan comparisons workers self params ty env value
    ct <- scalarType v.rep
    b <- scalarPlan comparisons workers self params ty (insert i v.rep env) body
    let local = varName (ALocal i)
    Just $ MkScalarPlan b.rep $ \dest =>
        ["\{ct} \{local};"] ++ v.emitTo (Just local) ++ b.emitTo dest
scalarPlan comparisons workers self params ty env (AConstCase _ scrutinee alts def) = do
    (tested, variable) <- scalarLocal env scrutinee
    branches <- traverse (\(MkAConstAlt c body) => do
        condition <- caseLiteral tested c
        plan <- scalarPlan comparisons workers self params ty env body
        Just (condition, plan)) alts
    fallback <- traverse (scalarPlan comparisons workers self params ty env) def
    let plans = map snd branches ++ maybe [] pure fallback
    first <- head' plans
    if null branches || not (all (\p => p.rep == first.rep) plans) then Nothing else do
        if isNothing fallback && not (tested == Predicate && sort (map fst branches) == ["0", "1"])
            then Nothing
            else Just $ MkScalarPlan first.rep $ \dest =>
                concatMap (\(lit, p) => ["if (\{variable} == \{lit}) {"] ++
                    map ("    " ++) (p.emitTo dest) ++ ["} else "]) branches ++
                ["{"] ++ (case fallback of
                    Just p => map ("    " ++) (p.emitTo dest)
                    Nothing => ["    IDRIS2_ABORT();"]) ++ ["}"]
scalarPlan _ _ _ _ _ _ _ = Nothing

-- Parameter types are established by actual typed uses in the body. This
-- prevents unboxing unused, erased, or polymorphic wrapper arguments.
scalarEvidence : SortedMap Name (PrimType, String) -> SortedMap Name (PrimType, Nat) -> PrimType -> Int -> ANF -> Bool
scalarEvidence comparisons workers ty param (ALet _ _ value body) =
    scalarEvidence comparisons workers ty param value || scalarEvidence comparisons workers ty param body
scalarEvidence _ _ ty param (AOp _ Nothing (Cast from to) [operand]) =
    ty == from && ALocal param == operand && isJust (scalarCast from to)
scalarEvidence _ _ ty param (AOp _ Nothing (ShiftR Bits64Type) [a, b]) =
    ty == Bits64Type && (ALocal param == a || ALocal param == b)
scalarEvidence comparisons workers ty param (AOp _ Nothing op [a, b]) =
    let operand = scalarArithmetic op <|> scalarComparison op in
        (map fst operand == Just ty) && (ALocal param == a || ALocal param == b)
scalarEvidence comparisons workers ty param (AAppName _ Nothing name args) =
    elem (ALocal param) args &&
    (map fst (lookup name comparisons) == Just ty || lookup name workers == Just (ty, length args))
scalarEvidence _ _ ty param
    (AExtPrim _ Nothing (DN "refcFixedSchemaScalar" _) (_ :: offset :: fallback :: _ :: captures)) =
    (ty == IntType && ALocal param == offset) ||
    (ty == Bits64Type && elem (ALocal param) (fallback :: captures))
scalarEvidence comparisons workers ty param (AConstCase _ sc alts def) =
    any (\(MkAConstAlt c body) =>
        (sc == ALocal param && primType c == Just ty) ||
        scalarEvidence comparisons workers ty param body) alts ||
    any (scalarEvidence comparisons workers ty param) def
scalarEvidence _ _ _ _ _ = False

-- Top-level binders retain their source types in the context. Only use
-- their positional evidence when the declared and generated arities agree.
declaredBits64Args : Term vars -> List Bool
declaredBits64Args (Bind _ _ (Pi _ rig _ ty) scope) =
    (case ty of
        PrimVal _ (PrT Bits64Type) => not (isErased rig)
        _ => False) :: declaredBits64Args scope
declaredBits64Args _ = []

-- Recognize a first-order fold by its ANF, not by the source function
-- name. The scalar planner checks every computation in the update and
-- refuses any use of the list pointer or any boxed/effectful operation.
bits64FoldUpdate : Name -> Int -> Bool -> ANF -> Maybe ANF
bits64FoldUpdate self tail listFirst (ALet fc i value body) =
    map (ALet fc i value) (bits64FoldUpdate self tail listFirst body)
bits64FoldUpdate self tail listFirst (AAppName fc Nothing name [ALocal a, ALocal b]) =
    if name /= self then Nothing else
        let next : Int = if listFirst then a else b
            acc : Int = if listFirst then b else a in
        if next == tail then Just (AV fc (ALocal acc)) else Nothing
bits64FoldUpdate _ _ _ _ = Nothing

bits64FoldBranches : List AConAlt -> Maybe (Int, Int, Int, ANF)
bits64FoldBranches
    [MkAConAlt _ NIL _ [] (AV _ (ALocal base)), MkAConAlt _ CONS _ [head, tail] step] =
        Just (base, head, tail, step)
bits64FoldBranches
    [MkAConAlt _ CONS _ [head, tail] step, MkAConAlt _ NIL _ [] (AV _ (ALocal base))] =
        Just (base, head, tail, step)
bits64FoldBranches _ = Nothing

bits64Fold : SortedMap Name (PrimType, String) -> SortedMap Name (PrimType, Nat)
          -> Name -> List Int -> ANF
          -> Maybe (Int, Int, Int, ScalarPlan)
bits64Fold comparisons scalarWorkers self [a, b] (AConCase _ (ALocal list) alts Nothing) = do
    (acc, listFirst) <- if list == a then Just (b, True)
                      else if list == b then Just (a, False) else Nothing
    (base, head, tail, step) <- bits64FoldBranches alts
    if base /= acc then Nothing else do
        update <- bits64FoldUpdate self tail listFirst step
        let scalarVars = fromList [(acc, Number Bits64Type), (head, Number Bits64Type)]
        plan <- scalarPlan comparisons scalarWorkers self [] Bits64Type scalarVars update
        -- Both inputs must have typed uses. The NIL branch alone does not
        -- prove the runtime representation of an accumulator or a head.
        if plan.rep == Number Bits64Type &&
           scalarEvidence comparisons scalarWorkers Bits64Type acc update &&
           scalarEvidence comparisons scalarWorkers Bits64Type head update
            then Just (list, acc, head, plan)
            else Nothing
bits64Fold _ _ _ _ _ = Nothing

-- The worker owns one list accumulator. It may return it unchanged or
-- transfer it into one cons and loop with a checked scalar update.
bits64BuilderBody : SortedMap Name (PrimType, String) -> Name -> List Int -> Int
                  -> SortedMap Int ScalarRep -> ANF -> Maybe (Bool, List String)
bits64BuilderBody _ _ _ list _ (AV _ (ALocal v)) =
    if v == list then Just (False, ["return \{varName (ALocal list)};"]) else Nothing
bits64BuilderBody comparisons self params list env
    (ALet _ i (ACon _ _ CONS (Just tag) [head, ALocal tail]) (AAppName _ Nothing target args)) =
    if self /= target || tail /= list || length params /= length args then Nothing else do
        payload <- scalarOperand env Bits64Type head
        next <- traverse (\(param, arg) =>
            if param == list
                then if arg == ALocal i then Just Nothing else Nothing
                else map Just (scalarOperand env Bits64Type arg)) (zip params args)
        let updates = mapMaybe (\(param, arg) => map (\x => (param, x)) arg) (zip params next)
        let listVar = varName (ALocal list)
        Just (True, map (\(param, value) => "uint64_t next_\{show param} = \{value};") updates ++
                    ["\{listVar} = idris2_newBits64ConsValue(\{payload}, \{listVar}, \{show tag});",
                     "idris2_sealConstructor((Value_Constructor *)\{listVar});"] ++
                    map (\(param, _) => "\{varName (ALocal param)} = next_\{show param};") updates ++
                    ["continue;"])
bits64BuilderBody comparisons self params list env (ALet _ i value body) = do
    v <- scalarPlan comparisons empty self [] Bits64Type env value
    ct <- scalarType v.rep
    (builds, rest) <- bits64BuilderBody comparisons self params list (insert i v.rep env) body
    let name = varName (ALocal i)
    Just (builds, ["\{ct} \{name};"] ++ v.emitTo (Just name) ++ rest)
bits64BuilderBody comparisons self params list env (AConstCase _ sc alts def) = do
    (rep, var) <- scalarLocal env sc
    branches <- traverse (\(MkAConstAlt c body) => do
        lit <- caseLiteral rep c
        plan <- bits64BuilderBody comparisons self params list env body
        Just (lit, plan)) alts
    fallback <- traverse (bits64BuilderBody comparisons self params list env) def
    if null branches || (isNothing fallback && not (rep == Predicate && sort (map fst branches) == ["0", "1"]))
        then Nothing else do
        let builds = any (fst . snd) branches || any fst fallback
        let code = concatMap (\(lit, (_, lines)) => ["if (\{var} == \{lit}) {"] ++
                        map ("    " ++) lines ++ ["} else"]) branches
        Just (builds, code ++ ["{"] ++ maybe ["    IDRIS2_ABORT();"] (map ("    " ++) . snd) fallback ++ ["}"])
bits64BuilderBody _ _ _ _ _ _ = Nothing

bits64Builder : SortedMap Name (PrimType, String) -> Name -> List Int -> ANF
              -> Maybe (Int, List String)
bits64Builder comparisons self params@[_, _, _] anf =
    head' $ mapMaybe (\list => do
        let scalars = filter (/= list) params
        if not (all (\i => scalarEvidence comparisons empty Bits64Type i anf) scalars)
            then Nothing else do
            let env = fromList (map (\i => (i, Number Bits64Type)) scalars)
            (builds, code) <- bits64BuilderBody comparisons self params list env anf
            if builds then Just (list, code) else Nothing) params
bits64Builder _ _ _ _ = Nothing

-- The first producer admitted to fusion prepends an arithmetic
-- progression. For n elements its first list head is seed+(n-1)*step.
-- Enumerating backwards preserves traversal order for noncommutative folds.
countdownComparison : SortedMap Name (PrimType, String) -> Int -> ANF -> Bool
countdownComparison comparisons count
    (ALet _ zero (APrimVal _ (B64 0)) (AAppName _ Nothing eq [ALocal lhs, ALocal rhs])) =
        lhs == count && rhs == zero && lookup eq comparisons == Just (Bits64Type, "==")
countdownComparison _ _ _ = False

literalUpdate : Bool -> Int -> ANF -> Maybe Bits64
literalUpdate True source
    (ALet _ literal (APrimVal _ (B64 k)) (AOp _ Nothing (Sub Bits64Type) [ALocal a, ALocal b])) =
        if source == a && literal == b then Just k else Nothing
literalUpdate False source
    (ALet _ literal (APrimVal _ (B64 k)) (AOp _ Nothing (Add Bits64Type) [ALocal a, ALocal b])) =
        if source == a && literal == b then Just k else Nothing
literalUpdate _ _ _ = Nothing

progressionStep : Name -> Int -> Int -> Int -> ANF -> Maybe Bits64
progressionStep self n seed list
    (ALet _ nextN decrement
        (ALet _ nextSeed increment (ALet _ node (ACon _ _ CONS (Just 1) [ALocal h, ALocal t])
            (AAppName _ Nothing name [ALocal a, ALocal b, ALocal c])))) =
        if self == name && n /= seed && h == seed && t == list &&
           a == nextN && b == nextSeed && c == node && literalUpdate True n decrement == Just 1
            then literalUpdate False seed increment
            else Nothing
progressionStep _ _ _ _ _ = Nothing

progressionBranches : Name -> Int -> Int -> Int -> List AConstAlt -> Maybe Bits64
progressionBranches self n seed list
    [MkAConstAlt one (AV _ (ALocal done)), MkAConstAlt zero step] =
        if show one == "1" && show zero == "0" && done == list
            then progressionStep self n seed list step
            else Nothing
progressionBranches _ _ _ _ _ = Nothing

progressionProducer : SortedMap Name (PrimType, String) -> Name -> ANFDef -> Maybe Bits64
progressionProducer comparisons self
    (MkAFun [n, seed, list] (ALet _ cond test (AConstCase _ (ALocal sc) alts Nothing))) =
        if cond == sc && countdownComparison comparisons n test
            then progressionBranches self n seed list alts
            else Nothing
progressionProducer _ _ _ = Nothing

-- A plan enters the table only after all its non-self native calls are
-- available. Keep the exact plans used for emission so every native call
-- has a matching declaration and definition.
scalarFunctionPlans : SortedMap Name (PrimType, String) -> List (Name, ANFDef)
                   -> SortedMap Name (PrimType, String, ScalarPlan)
scalarFunctionPlans comparisons defs = discover (length defs) empty empty where
    candidates : List PrimType
    candidates = [Bits64Type, IntType, Int64Type, Bits32Type, Int32Type,
                  Int16Type, Bits16Type, Bits8Type, Int8Type, CharType, DoubleType]

    planFunction : SortedMap Name (PrimType, Nat) -> (Name, ANFDef)
                -> Maybe (Name, PrimType, Nat, String, ScalarPlan)
    planFunction workers (name, MkAFun args body) =
        if null args || length args > MaxExtractFunArgs || isJust (lookup name workers)
            then Nothing
            else head' $ mapMaybe (\ty => do
                ct <- nativeType ty
                if not (all (\i => scalarEvidence comparisons workers ty i body) args) then Nothing else do
                    plan <- scalarPlan comparisons workers name args ty
                        (fromList (map (\i => (i, Number ty)) args)) body
                    if plan.rep == Number ty then Just (name, ty, length args, ct, plan) else Nothing) candidates
    planFunction _ _ = Nothing

    discover : Nat -> SortedMap Name (PrimType, Nat)
            -> SortedMap Name (PrimType, String, ScalarPlan)
            -> SortedMap Name (PrimType, String, ScalarPlan)
    discover Z _ plans = plans
    discover (S fuel) workers plans =
        case mapMaybe (planFunction workers) defs of
            [] => plans
            fresh => discover fuel
                    (foldl (\m, (n, ty, arity, _, _) => insert n (ty, arity) m) workers fresh)
                    (foldl (\m, (n, ty, _, ct, plan) => insert n (ty, ct, plan) m) plans fresh)

-- Only classify results whose outer representation is known. An arbitrary
-- local may hold a suspended closure, even after evaluating its binding.
returnsValueDirectly : ANF -> Bool
returnsValueDirectly (ALet _ _ _ body) = returnsValueDirectly body
returnsValueDirectly (AConCase _ _ alts def) =
    all (\(MkAConAlt _ _ _ _ body) => returnsValueDirectly body) alts &&
    all returnsValueDirectly def
returnsValueDirectly (AConstCase _ _ alts def) =
    all (\(MkAConstAlt _ body) => returnsValueDirectly body) alts &&
    all returnsValueDirectly def
returnsValueDirectly (ACon _ _ _ _ _) = True
returnsValueDirectly (APrimVal _ _) = True
returnsValueDirectly (AErased _) = True
returnsValueDirectly _ = False

-- A countdown that only appends a fixed string to its accumulator can
-- compute the final size up front. Verify the complete recursion shape.
repeatAppend : SortedMap Name (PrimType, String) -> Name -> List Int -> ANF
             -> Maybe (Int, Int, Int)
repeatAppend comparisons self [count, piece, acc]
    (ALet _ test condition (AConstCase _ (ALocal scrutinee)
        [MkAConstAlt one (AV _ (ALocal done)),
         MkAConstAlt zero (ALet _ next decrement
            (ALet _ joined (AOp _ Nothing StrAppend [ALocal before, ALocal part])
               (AAppName _ Nothing recur [ALocal n, ALocal p, ALocal a])))] Nothing)) =
    if scrutinee == test && countdownComparison comparisons count condition &&
       show one == "1" && show zero == "0" && acc == done &&
       literalUpdate True count decrement == Just 1 &&
       acc == before && piece == part && self == recur &&
       next == n && piece == p && joined == a
        then Just (count, piece, acc)
        else Nothing
repeatAppend _ _ _ _ = Nothing

scalarWorkerSignatures : List (Name, ANFDef) -> SortedMap Name (PrimType, String, ScalarPlan)
                       -> SortedMap Name (PrimType, Nat)
scalarWorkerSignatures defs plans = fromList $ mapMaybe (\(name, def) => case def of
    MkAFun args _ => map (\(ty, _, _) => (name, (ty, length args))) (lookup name plans)
    _ => Nothing) defs

schemaLoopInputs : ANF -> List (AVar, AVar, AVar)
schemaLoopInputs (AExtPrim _ Nothing (DN "refcFixedSchemaScalar" _)
    (buffer :: offset :: _ :: world :: _)) = [(buffer, offset, world)]
schemaLoopInputs (ALet _ _ value body) = schemaLoopInputs value ++ schemaLoopInputs body
schemaLoopInputs (AConstCase _ _ alts def) =
    concatMap (\(MkAConstAlt _ body) => schemaLoopInputs body) alts ++
    maybe [] schemaLoopInputs def
schemaLoopInputs _ = []

schemaLoopPlan : SortedMap Name (PrimType, String) -> SortedMap Name (PrimType, Nat) ->
                 Name -> ANFDef -> Maybe (List ScalarRep, ScalarPlan)
schemaLoopPlan comparisons workers name (MkAFun args body) = do
    let inputs = schemaLoopInputs body
    if null inputs || length args > MaxExtractFunArgs ||
       not (hasSelfTail name (length args) False body) then Nothing else do
        let classify : Int -> Maybe ScalarRep
            classify arg =
                if any (\(buffer, _, _) => buffer == ALocal arg) inputs then Just BorrowedBuffer
                else if any (\(_, _, world) => world == ALocal arg) inputs then Just ErasedWorld
                else if scalarEvidence comparisons workers Bits64Type arg body then Just (Number Bits64Type)
                else if scalarEvidence comparisons workers IntType arg body then Just (Number IntType)
                else Nothing
        reps <- traverse classify args
        plan <- scalarPlan comparisons workers name args Bits64Type (fromList (zip args reps)) body
        if plan.rep == Number Bits64Type then Just (reps, plan) else Nothing
schemaLoopPlan _ _ _ _ = Nothing

selectScalarPlan : List Int -> Maybe (PrimType, String, ScalarPlan) ->
                   Maybe (List ScalarRep, ScalarPlan) ->
                   Maybe (PrimType, String, ScalarPlan, List ScalarRep)
selectScalarPlan args (Just (ty, ct, plan)) _ =
    Just (ty, ct, plan, map (const (Number ty)) args)
selectScalarPlan _ Nothing (Just (reps, plan)) = Just (Bits64Type, "uint64_t", plan, reps)
selectScalarPlan _ Nothing Nothing = Nothing

createCFunctions : {auto c : Ref Ctxt Defs}
                -> {auto a : Ref ArgCounter Nat}
                -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
                -> {auto f : Ref FunctionDefinitions (List String)}
                -> {auto oft : Ref OutfileText Output}
                -> {auto il : Ref IndentLevel Nat}
                -> {auto h : Ref HeaderFiles (SortedSet String)}
                -> {auto sd : Ref StructDecls (SortedMap String (List (String, CFType)))}
                -> {auto cb : Ref CallbackDecls (SortedMap String (List CFType, CFType, Bool))}
                -> {default [] additionalFFILangs : List String}
                -> {default False internalWorker : Bool}
                -> SortedMap Name (PrimType, String, ScalarPlan)
                -> SortedMap Name (List ScalarRep, ScalarPlan)
                -> SortedMap Name (PrimType, Nat)
                -> SortedMap Name (PrimType, String)
                -> SortedMap Name Bits64
                -> SortedMap Name FusionConsumer
                -> SortedMap Name Nat
                -> Name
                -> ANFDef
                -> Core ()
createCFunctions {internalWorker} scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns n (MkAFun args anf) = do
    let nargs = length args
    fullName <- getFullName n
    let linkage = if internalWorker then "static " else ""
    let fn = linkage ++ "Value *\{cName fullName}"
            ++ (if nargs == 0 then "(void)"
               else if nargs > MaxExtractFunArgs then "(Value *var_arglist[\{show nargs}])"
               else ("\n(\n" ++ (showSep "\n" $ addCommaToList (map (\i =>  "  Value * var_" ++ (show i)) args))) ++ "\n)")
    update FunctionDefinitions $ \otherDefs => (fn ++ ";\n") :: otherDefs

    let scalar = selectScalarPlan args (lookup fullName scalarPlans) (lookup fullName schemaPlans)
    case (repeatAppend comparisons fullName args anf, scalar) of
        (Just (count, piece, acc), _) => do
            emit EmptyFC fn
            emit EmptyFC "{"
            increaseIndentation
            emit EmptyFC "idris2_safepoint_poll();"
            emit EmptyFC "uint64_t count = idris2_vp_to_Bits64(\{varName (ALocal count)});"
            removeVars [varName (ALocal count)]
            emit EmptyFC "return idris2_repeatStringAppend(count, \{varName (ALocal piece)}, \{varName (ALocal acc)});"
            decreaseIndentation
            emit EmptyFC "}\n"
        (_, Just (ty, ct, plan, reps)) => do
            let worker = "__idris2_refc_scalar_" ++ cName fullName
            let nativeArgs = map (\(i, rep) => fromMaybe ct (scalarType rep) ++ " " ++ varName (ALocal i)) (zip args reps)
            let unboxedArgs = map (\i => "scalar_" ++ show i) args
            let signature = "static \{ct} \{worker}(\{showSep ", " nativeArgs})"
            update FunctionDefinitions $ \decls => (signature ++ ";") :: decls
            emit EmptyFC (signature ++ " {")
            emit EmptyFC "    for (;;) {"
            emit EmptyFC "        idris2_safepoint_poll();"
            traverse_ (emit EmptyFC . ("        " ++)) (plan.emitTo Nothing)
            emit EmptyFC "    }"
            emit EmptyFC "}"
            emit EmptyFC fn
            emit EmptyFC "{"
            increaseIndentation
            traverse_ (\(i, tmp, rep) => do
                let value = varName (ALocal i)
                let rhs : String
                    rhs = case rep of
                        BorrowedBuffer => "((Value_Buffer *)\{value})->buffer"
                        ErasedWorld => "NULL"
                        -- compile-time only; a parameter is never a literal
                        IntegerLiteral _ => "NULL"
                        Number type => "idris2_vp_to_\{cPrimType type}(\{value})"
                        Predicate => "idris2_extractInt(\{value})"
                emit EmptyFC "\{fromMaybe ct (scalarType rep)} \{tmp} = \{rhs};")
                (zipWith (\(i, tmp), rep => (i, tmp, rep)) (zip args unboxedArgs) reps)
            let (borrowed, owned) = partition (\(_, rep) => rep == BorrowedBuffer) (zip args reps)
            removeVars (map (varName . ALocal . fst) owned)
            emit EmptyFC "\{ct} result = \{worker}(\{showSep ", " unboxedArgs});"
            -- The boxed owner keeps each raw buffer alive across all polls.
            removeVars (map (varName . ALocal . fst) borrowed)
            emit EmptyFC "return (Value*)idris2_mk\{cPrimType ty}(result);"
            decreaseIndentation
            emit EmptyFC "}\n"
        (_, Nothing) => case bits64Fold comparisons scalarWorkers fullName args anf of
            Just (list, acc, head, plan) => do
                let worker = "__idris2_refc_list_" ++ cName fullName
                let listVar = varName (ALocal list)
                let accVar = varName (ALocal acc)
                let headVar = varName (ALocal head)
                let emitFold : String -> String -> Core ()
                    emitFold signature advance = do
                        emit EmptyFC (signature ++ " {")
                        emit EmptyFC "    while (\{listVar}) {"
                        emit EmptyFC "        idris2_safepoint_poll();"
                        emit EmptyFC "        Value_Constructor *node = (Value_Constructor *)\{listVar};"
                        emit EmptyFC "        uint64_t \{headVar} = idris2_listHeadBits64(node);"
                        emit EmptyFC "        \{listVar} = \{advance};"
                        traverse_ (emit EmptyFC . ("        " ++)) (plan.emitTo (Just accVar))
                        emit EmptyFC "    }"
                        emit EmptyFC "    return \{accVar};"
                        emit EmptyFC "}"
                emitFold "static uint64_t \{worker}(Value *\{listVar}, uint64_t \{accVar})"
                         "idris2_consumeListTail(node)"
                when (isJust (lookup fullName consumers)) $ do
                    let borrowed = "__idris2_refc_list_borrowed_" ++ cName fullName
                    let native = borrowed ++ "_native"
                    emitFold "static uint64_t \{native}(Value *\{listVar}, uint64_t \{accVar})"
                             "node->args[1]"
                    let signature = "static Value *\{borrowed}(Value *\{listVar}, Value *\{accVar})"
                    update FunctionDefinitions $ \decls => (signature ++ ";") :: decls
                    emit EmptyFC (signature ++ " {")
                    emit EmptyFC "    uint64_t scalar_acc = idris2_vp_to_Bits64(\{accVar});"
                    emit EmptyFC "    idris2_removeReference(\{accVar});"
                    emit EmptyFC "    return idris2_mkBits64(\{native}(\{listVar}, scalar_acc));"
                    emit EmptyFC "}"
                emit EmptyFC fn
                emit EmptyFC "{"
                increaseIndentation
                emit EmptyFC "uint64_t scalar_acc = idris2_vp_to_Bits64(\{accVar});"
                removeVars [accVar]
                emit EmptyFC "return idris2_mkBits64(\{worker}(\{listVar}, scalar_acc));"
                decreaseIndentation
                emit EmptyFC "}\n"
            Nothing => case bits64Builder comparisons fullName args anf of
                Just (list, lines) => do
                    let worker = "__idris2_refc_builder_" ++ cName fullName
                    let native = map (\i => (if i == list then "Value *" else "uint64_t ") ++ varName (ALocal i)) args
                    emit EmptyFC "static Value *\{worker}(\{showSep ", " native}) {"
                    emit EmptyFC "    for (;;) {"
                    emit EmptyFC "        idris2_safepoint_poll();"
                    traverse_ (emit EmptyFC . ("        " ++)) lines
                    emit EmptyFC "    }"
                    emit EmptyFC "}"
                    emit EmptyFC fn
                    emit EmptyFC "{"
                    increaseIndentation
                    let words = filter (/= list) args
                    traverse_ (\i => emit EmptyFC "uint64_t scalar_\{show i} = idris2_vp_to_Bits64(\{varName (ALocal i)});") words
                    removeVars (map (varName . ALocal) words)
                    let call = map (\i => if i == list then varName (ALocal i) else "scalar_" ++ show i) args
                    emit EmptyFC "return \{worker}(\{showSep ", " call});"
                    decreaseIndentation
                    emit EmptyFC "}\n"
                Nothing => emitBoxedFunction fullName fn args anf

  where
    emitBoxedFunction : Name -> String -> List Int -> ANF -> Core ()
    emitBoxedFunction fullName fn args anf = do
        let nargs = length args
        let argsVars = fromList $ ALocal <$> args
        let (bodyFreeVars, letUses) = letBodyFreeVariables anf
        let shouldDrop = difference argsVars bodyFreeVars
        let argsNrs = getArgsNrList args Z
        emit EmptyFC fn
        emit EmptyFC "{"
        increaseIndentation
        let constructorTail = nargs <= MaxExtractFunArgs && hasSelfTail fullName nargs True anf
        let selfTail = constructorTail || (nargs <= MaxExtractFunArgs && hasSelfTail fullName nargs False anf)
        let position = if selfTail then InSelfTailPosition fullName args constructorTail else InTailPosition
        when constructorTail $ do
            emit EmptyFC "Value *refc_result = NULL;"
            emit EmptyFC "Value **refc_destination = &refc_result;"
        when selfTail $ do
            emit EmptyFC "for (;;) {"
            increaseIndentation
        emit EmptyFC "idris2_safepoint_poll();"
        when (nargs > MaxExtractFunArgs) $ do
          _ <- foldlC (\i, j => do
             emit EmptyFC "Value *var_\{show j} = var_arglist[\{show i}];"
             pure $ i + 1) 0 args
          pure ()
        removeVars (varName <$> Prelude.toList shouldDrop)
        source <- lookupCtxtExact fullName (gamma !(get Ctxt))
        let declared = maybe [] (\def => declaredBits64Args def.type) source
        let matching = if length declared == nargs
              then map fst (filter snd (zip args declared))
              else []
        let inferred = filter (\i => scalarEvidence comparisons empty Bits64Type i anf) args
        let bits = fromList (map ALocal (matching ++ inferred))
        _ <- newRef EnvTracker (MkEnv bodyFreeVars empty letUses empty comparisons bits empty producers consumers directReturns)
        result <- cStatementsFromANF anf position
        case constructorTail of
            True => do
                emit EmptyFC "if (refc_destination == &refc_result) return \{result};"
                emit EmptyFC "*refc_destination = idris2_trampoline(\{result});"
                emit EmptyFC "return refc_result;"
            False => emit EmptyFC "return \{result};"
        when selfTail $ do
            decreaseIndentation
            emit EmptyFC "}"
        decreaseIndentation
        emit EmptyFC  "}\n"
        emit EmptyFC  ""
        pure ()


createCFunctions scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns n (MkACon Nothing _ _) = do
  let n' = cName n
  update FunctionDefinitions $ \otherDefs => "char const idris2_constr_\{n'}[];" :: otherDefs
  emit EmptyFC "char const idris2_constr_\{n'}[] = \{cStringQuoted $ show n};"
  pure ()

createCFunctions scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns n (MkACon tag arity nt) = do
  emit EmptyFC $ ( "// \{show n} Constructor tag " ++ show tag ++ " arity " ++ show arity) -- Nothing to compile here


createCFunctions scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns n (MkAForeign ccs fargs ret) = do
  -- Collect CFStruct types for struct descriptor codegen (always).
  let allStructs = foldl (\m, ft => mergeWith const m (collectCFStructs ft))
                         empty (ret :: fargs)
  update StructDecls (mergeWith const allStructs)
  -- Collect CFFun types for libffi trampolines only for "C:" bindings.
  -- "RefC:" bindings receive Value_Closure* directly and don't need libffi.
  let isRefCBinding = case parseCC (additionalFFILangs ++ ["RefC", "C"]) ccs of
        Just ("RefC", _) => True
        _                => False
  unless isRefCBinding $ do
    let allCbs = foldl (\m, ft => mergeWith (\x, _ => x) m (collectCFFuns ft))
                       empty fargs
    for_ (SortedMap.toList allCbs) $ \(_, (args, result, _)) =>
      unless (all callbackValue args && (callbackVoid result || callbackValue result)) $
        throw (GenericMsg EmptyFC ("RefC: unsupported C callback signature for " ++ show n ++
                                   ": " ++ show args ++ " -> " ++ show result))
    update CallbackDecls (mergeWith (\x, _ => x) allCbs)

  case parseCC (additionalFFILangs ++ ["RefC", "C"]) ccs of
      Just (lang, fctForeignName :: extLibOpts) => do
          let cLang = if lang == "RefC"
                         then CLangRefC
                         else CLangC
          let isStandardFFI = elem lang $ the (List String) ["RefC", "C"]
          let fctName = if isStandardFFI
                           then UN $ Basic $ fctForeignName
                           else NS (mkNamespace lang) n
          if isStandardFFI
             then case filter (/= "owned-string") extLibOpts of
                      [lib, header] => update HeaderFiles $ insert header
                      -- "C:funcname, header.h" — one field, treat as header if it ends in ".h"
                      [h] => when (isSuffixOf ".h" h) $ update HeaderFiles $ insert h
                      _ => pure ()
             else emit EmptyFC $ additionalFFIStub fctName fargs ret
          let fnDef = "Value *" ++ (cName n) ++ "(" ++ showSep ", " (replicate (length fargs) "Value *") ++ ");"
          update FunctionDefinitions $ \otherDefs => (fnDef ++ "\n") :: otherDefs
          typeVarNameArgList <- createFFIArgList fargs

          emitFDef n typeVarNameArgList
          emit EmptyFC "{"
          increaseIndentation
          emit EmptyFC "idris2_safepoint_poll();"
          emit EmptyFC $ " // ffi call to " ++ cName fctName
          let scopedArgs : List (String, List CFType, CFType, Bool)
              scopedArgs = if lang == "RefC" then [] else mapMaybe callbackArg typeVarNameArgList
          for_ scopedArgs $ \(var, args, result, hw) => do
            let resultType = if callbackVoid result then "void" else cTypeOfCFType result
            let argTypes = if null args then "void" else showSep ", " (map cTypeOfCFType args)
            emit EmptyFC $ "idris2_callback_scope scope_" ++ var ++ " = {0};"
            emit EmptyFC $ resultType ++ " (*callback_" ++ var ++ ")(" ++ argTypes ++ ") = " ++
                "idris2_make_cb_" ++ cbKey args result hw ++ "(&scope_" ++ var ++ ", " ++ var ++ ");"
          let releaseCallbacks : Core ()
              releaseCallbacks = traverse_
                (\var => emit EmptyFC $ "idris2_release_callback(&scope_" ++ var ++ ");")
                (map fst scopedArgs)
          let foreignArg : (String, String, CFType) -> String
              foreignArg (_, var, ty@(CFFun _ _)) =
                if lang == "RefC" then extractValue cLang ty var else "callback_" ++ var
              foreignArg (_, var, ty) = extractValue cLang ty var
          let callArguments = case ret of
                CFIORes _ => discardLastArgument typeVarNameArgList
                _ => typeVarNameArgList
          let call = cName fctName ++ "(" ++ showSep ", " (map foreignArg callArguments) ++ ")"
          let removeVarsArgList = removeVars ((\(_, var, _) => var) <$> typeVarNameArgList)
          let emitVoid : Core ()
              emitVoid = do
                emit EmptyFC $ call ++ ";"
                releaseCallbacks
                removeVarsArgList
                emit EmptyFC "return NULL;"
          -- Only annotated malloc-owned strings transfer ownership. Ordinary
          -- C strings (including static data) must never be blindly freed.
          let emitReturn : CFType -> Core () = \ty => do
                emit EmptyFC $ "Value *result = (Value*)" ++ packCFType ty "retVal" ++ ";"
                case ty of
                  CFString => when (lang == "RefC" && elem "owned-string" extLibOpts) $
                                emit EmptyFC "free(retVal);"
                  _ => pure ()
                removeVarsArgList
                emit EmptyFC "return result;"
          case ret of
              CFIORes CFUnit => emitVoid
              CFUnit => emitVoid
              CFIORes result => do
                  emit EmptyFC $ cTypeOfCFType result ++ " retVal = " ++ call ++ ";"
                  releaseCallbacks
                  emitReturn result
              result => do
                  emit EmptyFC $ cTypeOfCFType result ++ " retVal = " ++ call ++ ";"
                  releaseCallbacks
                  emitReturn result

          decreaseIndentation
          emit EmptyFC "}"
      _ => do
          -- No C/RefC binding found. Emit a named stub so that if the function
          -- is called at runtime the error names the Idris function rather than
          -- printing a generic "missing FFI" message.
          -- Use additionalFFIHelper (not additionalFFIStub) to avoid emitting a
          -- function pointer that would conflict with the Value* forward declaration.
          log "compiler.refc" 1 $
            "Warning: \{show n} has no \"C:\" or \"RefC:\" foreign binding. " ++
            "A stub will be emitted that prints an error and calls exit(1) at runtime. " ++
            "Add a %foreign \"C:your_func\" or \"RefC:your_func\" annotation to fix this."
          emit EmptyFC $ additionalFFIHelper n fargs ret
          let fnDef = "Value *" ++ (cName n) ++ "(" ++ showSep ", " (replicate (length fargs) "Value *") ++ ");"
          update FunctionDefinitions $ \otherDefs => (fnDef ++ "\n") :: otherDefs
          typeVarNameArgList <- createFFIArgList fargs
          emitFDef n typeVarNameArgList
          emit EmptyFC "{"
          increaseIndentation
          emit EmptyFC "idris2_safepoint_poll();"
          emit EmptyFC $ cName n ++ "_refc_unimplemented(" ++
                         showSep ", " (map (\(_, vn, vt) => extractValue CLangC vt vn)
                                           (discardLastArgument typeVarNameArgList)) ++ ");"
          emit EmptyFC "return NULL;"
          decreaseIndentation
          emit EmptyFC "}"

  where
    callbackArg : (String, String, CFType) -> Maybe (String, List CFType, CFType, Bool)
    callbackArg (_, var, ty@(CFFun _ _)) =
      let (args, result, hw) = flattenCFFun ty
       in Just (var, args, result, hw)
    callbackArg _ = Nothing

createCFunctions scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns n (MkAError exp) = throw $ InternalError "[refc] Error with expression: \{show exp}"
-- not really total but this way this internal error does not contaminate everything else


header : {auto f : Ref FunctionDefinitions (List String)}
      -> {auto o : Ref OutfileText Output}
      -> {auto il : Ref IndentLevel Nat}
      -> {auto h : Ref HeaderFiles (SortedSet String)}
      -> {auto _ : Ref ConstDef (SortedMap Constant ConstDef)}
      -> Core ()
header = do
    let initLines = """
      #include <runtime.h>
      /* \{ generatedString "RefC" } */

      """
    let headerFiles = Prelude.toList !(get HeaderFiles)
    fns <- get FunctionDefinitions
    update OutfileText $ appendL $
        [initLines] ++
        map (\h => "#include <\{h}>\n") headerFiles ++
        ["\n// function definitions"] ++
        fns ++
        ["\n// constant value definitions"] ++
        map (uncurry genConstant) (SortedMap.toList !(get ConstDef))
  where
    go : ConstDef -> String -> String -> String -> String
    go cdef ty tag v =
      "static Value_\{ty} const \{constantName cdef}"
        ++ " = { IDRIS2_STOCKVAL(\{tag}_TAG), \{v} };"
    genConstant : Constant -> ConstDef -> String
    genConstant c cdef = case c of
      I x   => go cdef "Int64" "INT64" (showIntMin x)
      I64 x => go cdef "Int64" "INT64" (showInt64Min x)
      B64 x => go cdef "Bits64" "BITS64" "UINT64_C(\{show x})"
      Db x  => go cdef "Double" "DOUBLE" (show x)
      Str x => go cdef "String" "STRING" (cStringQuoted x)
      _ => "/* bad constant */"





footer : {auto il : Ref IndentLevel Nat}
      -> {auto f : Ref OutfileText Output}
      -> {auto h : Ref HeaderFiles (SortedSet String)}
      -> Core ()
footer = do
    emit EmptyFC """

      // main function
      int main(int argc, char *argv[])
      {
          \{ ifThenElse (contains "idris_support.h" !(get HeaderFiles))
                        "idris2_setArgs(argc, argv);"
                        ""
          }
          idris2_safepoint_register_mutator();
          idris2_register_all_structs();
          Value *mainExprVal = __mainExpression_0();
          idris2_trampoline(mainExprVal);
          idris2_collectCycles();
          idris2_safepoint_unregister_mutator();
          return 0; // bye bye
      }
      """

-- Temporary constructor elimination operates before ownership and reuse
-- analysis. ANF gives each local a distinct number within its function, so
-- substituting projection locals with already evaluated field variables
-- cannot capture a binder.
constructorValue : ANF -> Maybe (Name, ConInfo, Maybe Int, List AVar, ANF -> ANF)
constructorValue (ACon _ name info tag fields) =
    Just (name, info, tag, fields, id)
constructorValue (ALet fc var value body) = do
    (name, info, tag, fields, rebuild) <- constructorValue body
    Just (name, info, tag, fields, ALet fc var value . rebuild)
constructorValue _ = Nothing

-- FrameHeader fields are all fixed-width primitives. A selector can therefore
-- borrow the already evaluated field with no changes to finalizer ordering.
projectFrame : Int -> Name -> ConInfo -> Maybe Int -> List AVar -> ANF -> ANF
projectFrame header con info tag fields = go where
    go : ANF -> ANF
    go original@(AConCase fc (ALocal local)
        [MkAConAlt n i t args (AV _ (ALocal field))] Nothing) =
        if local == header && n == con && i == info && t == tag
            then case find (\(arg, _) => arg == field) (zip args fields) of
                      Just (_, value) => AV fc value
                      Nothing => original
            else original
    go (ALet fc local value body) = ALet fc local (go value) (go body)
    go (AConCase fc sc alts def) = AConCase fc sc
        (map (\(MkAConAlt n i t args body) => MkAConAlt n i t args (go body)) alts) (map go def)
    go (AConstCase fc sc alts def) = AConstCase fc sc
        (map (\(MkAConstAlt c body) => MkAConstAlt c (go body)) alts) (map go def)
    go leaf = leaf

frameSuccess : Int -> ANF -> ANF -> Maybe ANF
frameSuccess header selected (ALet _ local value (ACon _ _ JUST _ [ALocal ref])) = do
    (con, info, tag, fields, rebuild) <- constructorValue value
    let frame = NS (mkNamespace "Data.Buffer.FrameHeader") (UN (Basic "MkFrameHeader"))
    if local /= ref || con /= frame || length fields /= 4 || elem ANull fields
        then Nothing
        else let projected = projectFrame header con info tag fields selected in
             if contains (ALocal header) (freeVariables projected)
                then Nothing
                else Just (rebuild projected)
frameSuccess header selected (ALet fc local value body) =
    map (ALet fc local value) (frameSuccess header selected body)
frameSuccess _ _ _ = Nothing

-- Evaluate the original bounds check and loads in place. Enter the caller's
-- original alternatives while the header fields are still individual locals.
-- The exact two-branch shape avoids duplicating either continuation.
frameProducer : Int -> ANF -> ANF -> ANF -> Maybe ANF
frameProducer header accept reject (ALet fc local value body) =
    map (ALet fc local value) (frameProducer header accept reject body)
frameProducer header accept reject (AConstCase fc test
    [MkAConstAlt no (ACon _ _ NOTHING _ []), MkAConstAlt yes present] Nothing) = do
    if no == yes then Nothing else do
        success <- frameSuccess header accept present
        Just (AConstCase fc test [MkAConstAlt yes success] (Just reject))
frameProducer _ _ _ _ = Nothing

fuseFrameProjection : Int -> ANF -> ANF -> Maybe ANF
fuseFrameProjection result value (AConCase _ (ALocal sc)
    [MkAConAlt _ JUST _ [header] accept, MkAConAlt _ NOTHING _ [] reject] Nothing) =
    if result /= sc then Nothing else do
        fused <- frameProducer header accept reject value
        if contains (ALocal result) (freeVariables fused) then Nothing else Just fused
fuseFrameProjection _ _ _ = Nothing

temporaryConstructorCase : Int -> ANF -> ANF -> Maybe (List (Int, AVar), ANF)
temporaryConstructorCase var value
    (AConCase _ (ALocal scrutinee) [MkAConAlt other altInfo altTag args selected] Nothing) =
    if var /= scrutinee then Nothing else do
        (name, info, tag, fields, rebuild) <- constructorValue value
        let used = freeVariables selected
        -- Keep constructors with an unused field. Removing the node could
        -- otherwise move a field's last release across a finalizer or IO.
        if name /= other || info /= altInfo || tag /= altTag ||
           info == NIL || info == NOTHING || info == ZERO || info == UNIT ||
           length args /= length fields || contains (ALocal var) used ||
           not (all (\i => contains (ALocal i) used) args)
            then Nothing
            else Just (zip args fields, rebuild selected)
temporaryConstructorCase _ _ _ = Nothing

-- Split off a terminal append while preserving the bindings that evaluate
-- its operands. A fused append can itself feed the next append in a chain.
appendValue : ANF -> Maybe (FC, List AVar, ANF -> ANF)
appendValue (AOp fc Nothing StrAppend [a, b]) = Just (fc, [a, b], id)
appendValue (AExtPrim fc Nothing (MN "refcAppendStrings" 0) args) =
    Just (fc, args, id)
appendValue (ALet fc var value body) = do
    (loc, args, rebuild) <- appendValue body
    Just (loc, args, ALet fc var value . rebuild)
appendValue _ = Nothing

appendContinuation : Int -> ANF -> Maybe (FC, List AVar, ANF -> ANF)
appendContinuation var (ALet fc local value body) = do
    if contains (ALocal var) (freeVariables value) then Nothing else do
        (loc, args, rebuild) <- appendContinuation var body
        Just (loc, args, ALet fc local value . rebuild)
appendContinuation _ expr = appendValue expr

fuseAppend : Int -> ANF -> ANF -> Maybe ANF
fuseAppend var value body = do
    (_, left, before) <- appendValue value
    (loc, right, after) <- appendContinuation var body
    let (prefixArgs, occurrence) = break (== ALocal var) right
    case occurrence of
        _ :: remaining =>
            if elem (ALocal var) remaining || length left + length right > 65
                then Nothing
                else Just (before (after (AExtPrim loc Nothing
                          (MN "refcAppendStrings" 0) (prefixArgs ++ left ++ remaining))))
        [] => Nothing

eliminateTemporaryConstructors : SortedMap Int AVar -> ANF -> ANF
eliminateTemporaryConstructors subst = go where
    rename : AVar -> AVar
    rename original@(ALocal i) = fromMaybe original (lookup i subst)
    rename ANull = ANull

    go : ANF -> ANF
    go (AV fc v) = AV fc (rename v)
    go (AAppName fc lazy name args) = AAppName fc lazy name (map rename args)
    go (AUnderApp fc name missing args) = AUnderApp fc name missing (map rename args)
    go (AApp fc lazy callee arg) = AApp fc lazy (rename callee) (rename arg)
    go (ALet fc var value body) =
        case fuseFrameProjection var value body of
            Just projected => go projected
            Nothing => case temporaryConstructorCase var value body of
                Just (bindings, selected) =>
                    let projected = foldl (\env, (i, field) => insert i (rename field) env) subst bindings in
                        eliminateTemporaryConstructors projected selected
                Nothing =>
                    let value' = go value
                        body' = go body in
                    fromMaybe (ALet fc var value' body') (fuseAppend var value' body')
    go (ACon fc name info tag fields) = ACon fc name info tag (map rename fields)
    go (AOp fc lazy op args) = AOp fc lazy op (map rename args)
    go (AExtPrim fc lazy name args) = AExtPrim fc lazy name (map rename args)
    go (AConCase fc sc alts def) =
        AConCase fc (rename sc)
            (map (\(MkAConAlt name info tag args body) => MkAConAlt name info tag args (go body)) alts)
            (map go def)
    go (AConstCase fc sc alts def) =
        AConstCase fc (rename sc)
            (map (\(MkAConstAlt constant body) => MkAConstAlt constant (go body)) alts) (map go def)
    go leaf = leaf

removeTemporaryConstructors : ANFDef -> ANFDef
removeTemporaryConstructors (MkAFun args body) =
    MkAFun args (eliminateTemporaryConstructors empty body)
removeTemporaryConstructors def = def

record FieldWorker where
    constructor MkFieldWorker
    workerName : Name
    constructorName : Name
    constructorInfo : ConInfo
    constructorTag : Maybe Int
    fieldArgs : List Int
    body : ANF

-- Match only unary entries that immediately unpack one constructor. Keep the
-- boxed entry untouched for callers that already have a materialized value.
fieldWorker : SortedSet String -> Name -> ANFDef -> Maybe FieldWorker
fieldWorker occupied name
    (MkAFun [arg] (AConCase _ (ALocal scrutinee)
        [MkAConAlt con info tag fields selected] Nothing)) = do
    let worker = MN ("__idris2_refc_fields_" ++ cName name) 0
    let used = freeVariables selected
    if arg /= scrutinee || contains (cName worker) occupied ||
       info == NIL || info == NOTHING || info == ZERO || info == UNIT ||
       length fields < 2 || length fields > MaxExtractFunArgs ||
       contains (ALocal arg) used || not (all (\i => contains (ALocal i) used) fields)
       then Nothing
       else Just (MkFieldWorker worker con info tag fields selected)
fieldWorker _ _ _ = Nothing

data FieldWorkersUsed : Type where

specializeFieldCalls : {auto used : Ref FieldWorkersUsed (SortedMap Name ANFDef)}
                    -> SortedMap Name FieldWorker -> ANF -> Core ANF
specializeFieldCalls candidates = go where
    specialize : Int -> ANF -> ANF -> Maybe (FieldWorker, ANF)
    specialize var value (AAppName fc Nothing callee [ALocal arg]) = do
        worker <- lookup callee candidates
        (con, info, tag, fields, rebuild) <- constructorValue value
        if var /= arg || con /= worker.constructorName || info /= worker.constructorInfo ||
           tag /= worker.constructorTag || length fields /= length worker.fieldArgs ||
           elem ANull fields
            then Nothing
            else Just (worker, rebuild (AAppName fc Nothing worker.workerName fields))
    specialize _ _ _ = Nothing

    rewriteDefault : Maybe ANF -> Core (Maybe ANF)
    go : ANF -> Core ANF
    go (ALet fc var value body) =
        case specialize var value body of
            Just (worker, call) => do
                update FieldWorkersUsed (insert worker.workerName (MkAFun worker.fieldArgs worker.body))
                go call
            Nothing => pure (ALet fc var !(go value) !(go body))
    go (AConCase fc sc alts def) = do
        alts' <- traverse (\(MkAConAlt name info tag args body) =>
            pure (MkAConAlt name info tag args !(go body))) alts
        pure (AConCase fc sc alts' !(rewriteDefault def))
    go (AConstCase fc sc alts def) = do
        alts' <- traverse (\(MkAConstAlt constant body) =>
            pure (MkAConstAlt constant !(go body))) alts
        pure (AConstCase fc sc alts' !(rewriteDefault def))
    go leaf = pure leaf

    rewriteDefault Nothing = pure Nothing
    rewriteDefault (Just body) = pure (Just !(go body))

-- Workers have translation-unit-local linkage. Only specialize when the
-- whole-program ANF is available and emit only workers reached by rewrites.
specializeFieldFunctions : {auto c : Ref Ctxt Defs}
                        -> Bool -> List (Name, ANFDef) -> Core (List (Name, ANFDef), List (Name, ANFDef))
specializeFieldFunctions False defs = pure (defs, [])
specializeFieldFunctions True defs = do
    named <- traverse (\(n, d) => pure (n, !(getFullName n), d)) defs
    let occupied = fromList (map (\(_, full, _) => cName full) named)
    let candidates = fromList $ mapMaybe (\(n, full, d) => map (n,) (fieldWorker occupied full d)) named
    if null (SortedMap.toList candidates) then pure (defs, []) else do
        _ <- newRef FieldWorkersUsed empty
        rewritten <- traverse (\(n, d) => case d of
            MkAFun args body => pure (n, MkAFun args !(specializeFieldCalls candidates body))
            _ => pure (n, d)) defs
        pure (rewritten, SortedMap.toList !(get FieldWorkersUsed))

-- Verify the closure factory and callback body before specializing a fold.
-- A known first-order operator cannot inspect or capture the input list.
binaryBits64Operator : ANFDef -> Maybe (FC -> AVar -> AVar -> ANF)
binaryBits64Operator (MkAFun [a, b] (AOp _ Nothing op [ALocal x, ALocal y])) =
    if map fst (scalarArithmetic op) /= Just Bits64Type
        then Nothing
        else if a == x && b == y
             then Just (\fc, acc, head => AOp fc Nothing op [acc, head])
             else if a == y && b == x
                  then Just (\fc, acc, head => AOp fc Nothing op [head, acc])
                  else Nothing
binaryBits64Operator _ = Nothing

-- Primitive callbacks can be interleaved with other such folds. A general
-- scalar worker may recurse, so keep those folds on the independent path.
FoldCallback : Type
FoldCallback = (Bool, FC -> AVar -> AVar -> ANF)

binaryBits64Callback : SortedMap Name ANFDef -> SortedMap Name (PrimType, Nat)
                     -> Name -> ANFDef -> Maybe FoldCallback
binaryBits64Callback defs scalarWorkers name def =
    case def of
        MkAFun [] (AUnderApp _ target 2 []) =>
            case lookup target defs of
                Just targetDef => callback target targetDef
                Nothing => Nothing
        _ => callback name def
  where
    callback : Name -> ANFDef -> Maybe FoldCallback
    callback target targetDef =
        case binaryBits64Operator targetDef of
            Just op => Just (True, op)
            Nothing => if lookup target scalarWorkers == Just (Bits64Type, 2)
                then Just (False, \fc, acc, head => AAppName fc Nothing target [acc, head])
                else Nothing

-- Match the whole generic loop, including which argument supplies the
-- callback, how it is applied, and which values feed the recursive call.
genericFoldBody : Name -> ANFDef
                -> Maybe (Name -> (FC -> AVar -> AVar -> ANF) -> ANFDef)
genericFoldBody name (MkAFun [callback, acc, list] (AConCase fc (ALocal sc)
    [MkAConAlt nil NIL nilTag [] (AV nilFC (ALocal base)),
     MkAConAlt cons CONS consTag [head, tail]
         (ALet bindFC next
             (ALet _ partialApp (AApp _ Nothing (ALocal fn) (ALocal input))
                 (AApp _ Nothing (ALocal applied) (ALocal item)))
             (AAppName callFC Nothing recur [ALocal fn', ALocal next', ALocal tail']))] Nothing)) =
    if sc == list && acc == base && fn == callback && fn' == callback &&
       input == acc && applied == partialApp && item == head &&
       recur == name && next' == next && tail' == tail
        then Just $ \worker, build => MkAFun [acc, list] $
            AConCase fc (ALocal list)
                [MkAConAlt nil NIL nilTag [] (AV nilFC (ALocal acc)),
                 MkAConAlt cons CONS consTag [head, tail]
                    (ALet bindFC next (build bindFC (ALocal acc) (ALocal head))
                        (AAppName callFC Nothing worker [ALocal next, ALocal tail]))]
                Nothing
        else Nothing
genericFoldBody _ _ = Nothing

data KnownFoldWorkers : Type where

rewriteKnownFoldCalls : {auto used : Ref KnownFoldWorkers (SortedMap Name ANFDef)}
    -> SortedSet String
    -> SortedMap Name (Name -> (FC -> AVar -> AVar -> ANF) -> ANFDef)
    -> SortedMap Name FoldCallback
    -> SortedMap Int Name -> ANF -> Core ANF
rewriteKnownFoldCalls occupied folds callbacks known = go where
    rewriteDefault : Maybe ANF -> Core (Maybe ANF)
    go : ANF -> Core ANF
    go (ALet fc local value body) =
        let reference = case value of
                AAppName _ Nothing factory [] => Just factory
                AUnderApp _ target 2 [] => Just target
                _ => Nothing
            known' = case reference of
                Just target => if isJust (lookup target callbacks)
                    then insert local target known else known
                Nothing => known in
        do body' <- rewriteKnownFoldCalls occupied folds callbacks known' body
           let factory = isJust (lookup local known')
           if factory && not (contains (ALocal local) (freeVariables body'))
              then pure body'
              else pure (ALet fc local !(go value) body')
    go original@(AAppName fc Nothing name [ALocal callback, acc, list]) = do
        case (lookup name folds, lookup callback known) of
            (Just buildWorker, Just factory) => do
                case lookup factory callbacks of
                    Nothing => pure original
                    Just (primitive, op) => do
                        let callee = cName name
                        let stem = if primitive then "__idris2_refc_known_fold_"
                                                 else "__idris2_refc_known_scalar_fold_"
                        let worker = MN (stem ++ show (length callee) ++
                                         "_" ++ callee ++ "_" ++ cName factory) 0
                        if contains (cName worker) occupied then pure original else do
                            update KnownFoldWorkers (insert worker (buildWorker worker op))
                            pure (AAppName fc Nothing worker [acc, list])
            _ => pure original
    go (AConCase fc sc alts def) = do
        alts' <- traverse (\(MkAConAlt name info tag args body) =>
            pure (MkAConAlt name info tag args !(go body))) alts
        pure (AConCase fc sc alts' !(rewriteDefault def))
    go (AConstCase fc sc alts def) = do
        alts' <- traverse (\(MkAConstAlt c body) => pure (MkAConstAlt c !(go body))) alts
        pure (AConstCase fc sc alts' !(rewriteDefault def))
    go leaf = pure leaf

    rewriteDefault Nothing = pure Nothing
    rewriteDefault (Just body) = pure (Just !(go body))

specializeKnownFolds : Bool -> SortedMap Name (PrimType, String) -> List (Name, ANFDef)
                    -> Core (List (Name, ANFDef), List (Name, ANFDef))
specializeKnownFolds False _ defs = pure (defs, [])
specializeKnownFolds True comparisons defs = do
    let table = fromList defs
    let folds = fromList $ mapMaybe (\(n, d) => map (n,) (genericFoldBody n d)) defs
    if null (SortedMap.toList folds) then pure (defs, []) else do
        let scalarWorkers = scalarWorkerSignatures defs (scalarFunctionPlans comparisons defs)
        let callbacks = fromList $ mapMaybe (\(n, d) => map (n,) (binaryBits64Callback table scalarWorkers n d)) defs
        if null (SortedMap.toList callbacks)
            then pure (defs, [])
            else do
                let occupied = fromList (map (cName . fst) defs)
                _ <- newRef KnownFoldWorkers empty
                rewritten <- traverse (\(n, d) => case d of
                    MkAFun args body => pure (n, MkAFun args
                        !(rewriteKnownFoldCalls occupied folds callbacks empty body))
                    _ => pure (n, d)) defs
                pure (rewritten, SortedMap.toList !(get KnownFoldWorkers))

denseWordName : String -> Name
denseWordName name = NS (mkNamespace "Data.Buffer.DenseBits64") (UN (Basic name))

-- The shared library defines the portable entries. RefC selects native
-- implementations only when their argument and result ABIs still match.
nativeBufferBindings : List (Name, String, List CFType, CFType)
nativeBufferBindings =
    [dense "prim__get" "idris2_getDenseBits64" [CFBuffer, CFInt] CFUnsigned64,
     dense "prim__generate" "idris2_generateDenseBits64"
         [CFInt, CFFun CFInt CFUnsigned64] CFBuffer,
     dense "prim__fold" "idris2_foldDenseBits64"
         [CFBuffer, CFFun CFUnsigned64 (CFFun CFUnsigned64 CFUnsigned64), CFUnsigned64] CFUnsigned64,
     dense "prim__quadratic" "idris2_quadraticDenseBits64" [CFInt, CFUnsigned64] CFBuffer,
     dense "prim__affine" "idris2_affineDenseBits64" [CFInt, CFUnsigned64, CFUnsigned64] CFBuffer,
     dense "prim__sum" "idris2_sumDenseBits64" [CFBuffer, CFUnsigned64] CFUnsigned64,
     schema "prim__fits" "idris2_fixedBufferFits" [CFBuffer, CFInt, CFInt] CFUnsigned8,
     schema "unsafeReadField" "idris2_getFixedBufferField" [CFBuffer, CFInt, CFInt] CFUnsigned64,
     schema "prim__two" "idris2_decodeFixedTwoWords"
         [CFUser (UN (Basic "Type")) [], CFBuffer, CFInt,
          CFFun CFUnsigned64 (CFFun CFUnsigned64 result), result] result,
     binding "Data.Buffer.FrameHeader" "prim__getWord" "idris2_getDenseBits64"
         [CFBuffer, CFInt] CFUnsigned64]
  where
    binding : String -> String -> String -> List CFType -> CFType -> (Name, String, List CFType, CFType)
    binding ns entry symbol args ret =
        (NS (mkNamespace ns) (UN (Basic entry)), symbol, args ++ [CFWorld], CFIORes ret)

    dense : String -> String -> List CFType -> CFType -> (Name, String, List CFType, CFType)
    dense = binding "Data.Buffer.DenseBits64"

    schema : String -> String -> List CFType -> CFType -> (Name, String, List CFType, CFType)
    schema = binding "Data.Buffer.FixedSchema"

    result : CFType
    result = CFUser (NS (mkNamespace "Data.Buffer.FixedSchema") (UN (Basic "DecodeResult")))
                [CFUser (UN (Basic "__")) []]

sameBufferABI : CFType -> CFType -> Bool
sameBufferABI CFBuffer CFBuffer = True
sameBufferABI CFInt CFInt = True
sameBufferABI CFUnsigned8 CFUnsigned8 = True
sameBufferABI CFUnsigned64 CFUnsigned64 = True
sameBufferABI CFWorld CFWorld = True
sameBufferABI (CFIORes a) (CFIORes b) = sameBufferABI a b
sameBufferABI (CFFun a r) (CFFun b s) = sameBufferABI a b && sameBufferABI r s
sameBufferABI (CFUser n []) (CFUser m []) = n == m
sameBufferABI (CFUser n [a]) (CFUser m [b]) = n == m && sameBufferABI a b
sameBufferABI _ _ = False

selectNativeBufferBindings : {auto c : Ref Ctxt Defs} ->
                             List (Name, ANFDef) -> Core (List (Name, ANFDef))
selectNativeBufferBindings defs = traverse select defs where
    bindings : SortedMap Name (String, List CFType, CFType)
    bindings = SortedMap.fromList (map (\(n, symbol, args, ret) => (n, symbol, args, ret))
                                        nativeBufferBindings)

    select : (Name, ANFDef) -> Core (Name, ANFDef)
    select original@(name, MkAFun args _) = do
        Just (symbol, expectedArgs, expectedRet) <- pure (SortedMap.lookup name bindings)
            | Nothing => pure original
        Just def <- lookupCtxtExact name (gamma !(get Ctxt)) | Nothing => pure original
        Just (args', ret) <- catch (Just <$> foreignTypes (type def)) (\_ => pure Nothing)
            | Nothing => pure original
        if length args' /= length expectedArgs ||
           not (all id (zipWith sameBufferABI args' expectedArgs) && sameBufferABI ret expectedRet)
            then pure original
            else if length args == length args'
                then pure (name, MkAForeign ["RefC:" ++ symbol] args' ret)
                else case args' of
                    CFUser (UN (Basic "Type")) [] :: rest =>
                        if symbol == "idris2_decodeFixedTwoWords" && length args == length rest
                            then pure (name, MkAForeign ["RefC:idris2_decodeFixedTwoWordsValue"] rest ret)
                            else pure original
                    _ => pure original
    select original = pure original

-- After lifting, the callback has one index parameter and captures its
-- seed (and optionally its stride). DenseIndex is represented by its Int.
data DenseGenerator = UnitStep | CapturedStride Bool | Quadratic

denseGenerator : ANFDef -> Maybe DenseGenerator
denseGenerator (MkAFun [seed, index]
    (ALet _ castIndex (AOp _ Nothing (Cast IntType Bits64Type) [ALocal i])
       (AOp _ Nothing (Add Bits64Type) [ALocal left, ALocal right]))) =
    if i == index && ((left == seed && right == castIndex) ||
                      (right == seed && left == castIndex))
        then Just UnitStep else Nothing
denseGenerator (MkAFun [first, second, index]
    (ALet _ scaled
        (ALet _ castIndex (AOp _ Nothing (Cast IntType Bits64Type) [ALocal i])
           (AOp _ Nothing (Mul Bits64Type) [ALocal a, ALocal b]))
        (AOp _ Nothing (Add Bits64Type) [ALocal c, ALocal d]))) =
    let usesScaled = \cap => (c == cap && d == scaled) || (d == cap && c == scaled)
        usesIndex = \cap => (a == cap && b == castIndex) || (b == cap && a == castIndex) in
    if i /= index then Nothing
    else if usesScaled first && usesIndex second then Just (CapturedStride True)
    else if usesScaled second && usesIndex first then Just (CapturedStride False)
    else Nothing
denseGenerator (MkAFun [seed, index]
    (ALet _ castIndex (AOp _ Nothing (Cast IntType Bits64Type) [ALocal i])
        (ALet _ squared (AOp _ Nothing (Mul Bits64Type) [ALocal a, ALocal b])
            (AOp _ Nothing (Add Bits64Type) [ALocal left, ALocal right])))) =
    if i == index && a == castIndex && b == castIndex &&
       ((left == seed && right == squared) || (right == seed && left == squared))
        then Just Quadratic else Nothing
denseGenerator _ = Nothing

denseArguments : DenseGenerator -> List AVar -> Maybe (Name, List AVar)
denseArguments UnitStep [seed] =
    if seed == ANull then Nothing else Just (denseWordName "generateProgression", [seed])
denseArguments (CapturedStride firstSeed) [first, second] =
    if first == ANull || second == ANull then Nothing else
        Just (denseWordName "generateAffine", if firstSeed then [first, second] else [second, first])
denseArguments Quadratic [seed] =
    if seed == ANull then Nothing else Just (denseWordName "generateQuadratic", [seed])
denseArguments _ _ = Nothing

rewriteDenseGenerators : SortedMap Name DenseGenerator
    -> SortedMap Int (Name, List AVar) -> ANF -> ANF
rewriteDenseGenerators targets known = go where
    go : ANF -> ANF
    go (ALet fc local value body) =
        case value of
            AUnderApp _ callback 1 captures =>
                case lookup callback targets >>= (\plan => denseArguments plan captures) of
                    Just args =>
                        let changed = rewriteDenseGenerators targets (insert local args known) body in
                        if contains (ALocal local) (freeVariables changed)
                            then ALet fc local value changed else changed
                    Nothing => ALet fc local value (go body)
            _ => ALet fc local (go value) (go body)
    go original@(AAppName fc Nothing name [size, ALocal callback, world]) =
        if name == denseWordName "generate" then
            case lookup callback known of
                Just (helper, args) => AAppName fc Nothing helper (size :: args ++ [world])
                Nothing => original
        else original
    go (AConCase fc sc alts def) =
        AConCase fc sc (map (\(MkAConAlt n info tag args body) =>
            MkAConAlt n info tag args (go body)) alts) (map go def)
    go (AConstCase fc sc alts def) =
        AConstCase fc sc (map (\(MkAConstAlt c body) =>
            MkAConstAlt c (go body)) alts) (map go def)
    go leaf = leaf

specializeDenseGenerators : List (Name, ANFDef) -> List (Name, ANFDef)
specializeDenseGenerators defs =
    let table = SortedMap.fromList defs in
    case (SortedMap.lookup (denseWordName "generateProgression") table,
          SortedMap.lookup (denseWordName "generateAffine") table) of
        (Just (MkAFun [_, _, _] _), Just (MkAFun [_, _, _, _] _)) =>
            let quadraticAvailable = case SortedMap.lookup (denseWordName "generateQuadratic") table of
                    Just (MkAFun [_, _, _] _) => True
                    _ => False
                classify : (Name, ANFDef) -> Maybe (Name, DenseGenerator)
                classify (n, d) = case denseGenerator d of
                    Just Quadratic => if quadraticAvailable then Just (n, Quadratic) else Nothing
                    other => map (n,) other
                targets = SortedMap.fromList (mapMaybe classify defs) in
            map (\(n, def) => case def of
                MkAFun args body => (n, MkAFun args (rewriteDenseGenerators targets empty body))
                _ => (n, def)) defs
        _ => defs

-- The native two-word decoder borrows the buffer and applies its success
-- closure exactly once, after two reads. A proven scalar closure with no
-- other uses can be called directly with the two native words.
specializeFixedSchemaCalls : Name -> SortedMap Name (PrimType, Nat) -> ANF -> ANF
specializeFixedSchemaCalls decoder workers = go where
    lower : ANF -> Int -> Name -> List AVar -> FC -> Name -> AVar -> AVar ->
            Int -> AVar -> AVar -> ANF
    lower original local target captures fc name buffer offset callback fallback world =
        let inputs = buffer :: offset :: fallback :: world :: captures in
        if name == decoder && local == callback && not (elem (ALocal local) inputs) &&
           not (elem ANull (buffer :: offset :: captures)) &&
           lookup target workers == Just (Bits64Type, length captures + 2)
            then AExtPrim fc Nothing (DN "refcFixedSchemaScalar" target) inputs
            else original

    go : ANF -> ANF
    go original@(ALet _ local (AUnderApp _ target 2 captures)
        (AAppName fc Nothing name [ANull, buffer, offset, ALocal callback, fallback, world])) =
        lower original local target captures fc name buffer offset callback fallback world
    go original@(ALet _ local (AUnderApp _ target 2 captures)
        (AAppName fc Nothing name [buffer, offset, ALocal callback, fallback, world])) =
        lower original local target captures fc name buffer offset callback fallback world
    go (ALet fc local value body) = ALet fc local (go value) (go body)
    go (AConCase fc sc alts def) = AConCase fc sc
        (map (\(MkAConAlt n info tag args body) => MkAConAlt n info tag args (go body)) alts)
        (map go def)
    go (AConstCase fc sc alts def) = AConstCase fc sc
        (map (\(MkAConstAlt c body) => MkAConstAlt c (go body)) alts) (map go def)
    go leaf = leaf

specializeFixedSchemas : List String -> SortedMap Name (PrimType, Nat) ->
                         List (Name, ANFDef) -> List (Name, ANFDef)
specializeFixedSchemas languages workers defs =
    let decoder = NS (mkNamespace "Data.Buffer.FixedSchema") (UN (Basic "prim__two")) in
    case SortedMap.lookup decoder (SortedMap.fromList defs) of
        Just (MkAForeign ccs args (CFIORes (CFUser _ _))) =>
            case (parseCC (languages ++ ["RefC", "C"]) ccs, args) of
                (Just ("RefC", ["idris2_decodeFixedTwoWords"]), _ :: rest) =>
                    if decoderABI rest then rewriteDefs decoder else defs
                (Just ("RefC", ["idris2_decodeFixedTwoWordsValue"]), _) =>
                    if decoderABI args then rewriteDefs decoder else defs
                _ => defs
        _ => defs
  where
    decoderABI : List CFType -> Bool
    decoderABI [CFBuffer, CFInt, CFFun CFUnsigned64 (CFFun CFUnsigned64 (CFUser _ _)),
                CFUser _ _, CFWorld] = True
    decoderABI _ = False

    rewriteDefs : Name -> List (Name, ANFDef)
    rewriteDefs decoder = map (\(name, def) => case def of
        MkAFun args body => (name, MkAFun args (specializeFixedSchemaCalls decoder workers body))
        _ => (name, def)) defs

export
generateCSourceFile : {auto c : Ref Ctxt Defs}
                   -> {default [] additionalFFILangs : List String}
                   -> {default True withMain : Bool}
                   -> List (Name, ANFDef)
                   -> (outn : String)
                   -> Core ()
generateCSourceFile originalDefs outn =
  do _ <- newRef ArgCounter 0
     _ <- newRef FunctionDefinitions []
     _ <- newRef ConstDef Data.SortedMap.empty
     _ <- newRef OutfileText DList.Nil
     _ <- newRef HeaderFiles empty
     _ <- newRef IndentLevel 0
     _ <- newRef StructDecls (the (SortedMap String (List (String, CFType))) empty)
     _ <- newRef CallbackDecls (the (SortedMap String (List CFType, CFType, Bool)) empty)
     selected <- selectNativeBufferBindings originalDefs
     let denseDefs : List (Name, ANFDef) =
         if withMain then specializeDenseGenerators selected else selected
     let simplified = map (\(name, def) => (name, removeTemporaryConstructors def)) denseDefs
     let comparisons = fromList $ mapMaybe (\(n, d) => map (\pair => (n, pair)) (comparisonBody d)) simplified
     (knownDefs, foldWorkers) <- specializeKnownFolds withMain comparisons simplified
     (defs, fieldWorkers) <- specializeFieldFunctions withMain knownDefs
     let workers = fieldWorkers ++ foldWorkers
     let producers = fromList $ mapMaybe (\(n, d) => map (\step => (n, step)) (progressionProducer comparisons n d)) defs
     scalarDefs <- traverse (\(n, d) => pure (!(getFullName n), d)) (defs ++ workers)
     let scalarPlans = scalarFunctionPlans comparisons scalarDefs
     let scalarWorkers = scalarWorkerSignatures scalarDefs scalarPlans
     let consumers = fromList $ mapMaybe (\(n, d) => case d of
             MkAFun args anf => do
                 (list, acc, head, plan) <- bits64Fold comparisons scalarWorkers n args anf
                 Just (n, (head' args == Just list, acc, head, plan.emitTo . Just))
             _ => Nothing) scalarDefs
     let directReturns = fromList $ mapMaybe (\(n, d) => case d of
             MkAFun args body =>
                 if returnsValueDirectly body || isJust (lookup n scalarPlans) ||
                    isJust (lookup n consumers)
                    then Just (n, length args) else Nothing
             _ => Nothing) scalarDefs
     let emitted = if withMain then specializeFixedSchemas additionalFFILangs scalarWorkers defs else defs
     mixedPlans <- traverse (\(n, d) => do
         full <- getFullName n
         pure (map (full,) (schemaLoopPlan comparisons scalarWorkers full d))) emitted
     let schemaPlans = SortedMap.fromList (catMaybes mixedPlans)
     traverse_ (uncurry $ createCFunctions {additionalFFILangs} scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns) emitted
     traverse_ (uncurry $ createCFunctions {additionalFFILangs, internalWorker = True}
                 scalarPlans schemaPlans scalarWorkers comparisons producers consumers directReturns) workers
     emitCallbackCode
     -- Wave 7, Item 5: warn when CFFun callbacks were collected but libffi is
     -- absent.  The generated idris2_make_cb_* stubs compile cleanly but call
     -- idris2_missing_ffi() at runtime, terminating the program.  Programs
     -- that only use "RefC:" bindings (Value_Closure* directly) are unaffected.
     do directives <- getDirectives RefC
        noFfi <- coreLift $ needsNoFfi directives
        callbacks <- get CallbackDecls
        when (noFfi && not (null (SortedMap.toList callbacks))) $
          log "compiler.refc" 1 $
            "[refc] Warning: " ++ show (length (SortedMap.toList callbacks)) ++
            " CFFun callback signature(s) were compiled but libffi is disabled " ++
            "(no-ffi directive or WASM/bare-metal target).  Any Idris closure " ++
            "passed to C as a callback will call idris2_missing_ffi() and abort " ++
            "at runtime.  Switch to %foreign \"RefC:...\" bindings to receive " ++
            "Value_Closure* directly without libffi."
        -- Wave 7, Item 4: warn when no-GMP mode is active.  In this mode the
        -- Integer type is silently backed by int64_t instead of GMP arbitrary-
        -- precision integers.  Overflow wraps without error or exception.
        noGmp <- coreLift $ needsNoGmp directives
        when noGmp $
          log "compiler.refc" 1 $
            "[refc] Note: GMP is disabled (no-gmp directive, WASM, or bare-metal " ++
            "target).  The Integer type is backed by int64_t; values outside " ++
            "[-2^63, 2^63-1] will overflow silently.  Use fixed-width integer " ++
            "types (Int64, Bits64) where overflow semantics matter."
     emitStructCode (not withMain) -- modular = True when no main, False for whole-program
     header -- added after the definition traversal in order to add all encountered function defintions
     when withMain footer
     fileContent <- get OutfileText
     let code = fastConcat (map (++ "\n") (reify fileContent))

     coreLift_ $ writeFile outn code
     log "compiler.refc" 10 $ "Generated C file " ++ outn

compileExprWhole : Ref Ctxt Defs
                -> Ref Syn SyntaxInfo
                -> (outputDir : String)
                -> ClosedTerm
                -> (outfile : String)
                -> Core (Maybe String)
compileExprWhole c s outputDir tm outfile = do
    let outn   = outputDir </> outfile ++ ".c"
    let outobj = outputDir </> outfile ++ ".o"
    let outexec = outputDir </> outfile
    coreLift_ $ mkdirAll outputDir
    let generator = denseWordName "generate"
    let helpers = [(generator, denseWordName "generateProgression"),
                   (generator, denseWordName "generateAffine"),
                   (generator, denseWordName "generateQuadratic")]
    cdata <- getCompileDataWith {linkedHelpers = helpers} [] False ANF tm
    let defs = anf cdata
    generateCSourceFile defs outn
    Just _ <- compileCObjectFile outn outobj
      | Nothing => pure Nothing
    compileCFile outobj outexec

||| Incremental-link entry point: link all pre-compiled module .o files
||| together with a generated main-only stub.
compileExprInc : Ref Ctxt Defs
              -> Ref Syn SyntaxInfo
              -> (outputDir : String)
              -> ClosedTerm
              -> (outfile : String)
              -> Core (Maybe String)
compileExprInc c s outputDir tm outfile = do
    defs <- get Ctxt
    case lookup RefC (allIncData defs) of
      Nothing => do
        log "compiler.refc" 5 "Missing incremental compile data for refc, reverting to whole program compilation"
        compileExprWhole c s outputDir tm outfile
      Just (mods, _) => do
        -- Generate a tiny main-only C file that calls into the pre-compiled modules.
        let mainCFile = outputDir </> outfile ++ "__main.c"
        let mainOFile = outputDir </> outfile ++ "__main.o"
        let outexec   = outputDir </> outfile
        coreLift_ $ mkdirAll outputDir
        let mainCode = """
              #include <runtime.h>
              #include <idris_support.h>
              /* \{ generatedString "RefC" } (incremental main) */

              // main function
              int main(int argc, char *argv[])
              {
                  idris2_setArgs(argc, argv);
                  idris2_safepoint_register_mutator();
                  Value *mainExprVal = __mainExpression_0();
                  idris2_trampoline(mainExprVal);
                  idris2_collectCycles();
                  idris2_safepoint_unregister_mutator();
                  return 0;
              }
              """
        Right () <- coreLift $ writeFile mainCFile mainCode
          | Left err => throw (FileErr mainCFile err)
        Just _ <- compileCObjectFile mainCFile mainOFile
          | Nothing => pure Nothing
        compileCFileInc (mainOFile :: mods) outexec

||| Compile a single Idris source module to a C object file (.o) for
||| later incremental linking.  No `main()` is emitted; structs
||| self-register via `__attribute__((constructor))`.
incCompile : Ref Ctxt Defs
          -> Ref Syn SyntaxInfo
          -> (sourceFile : String)
          -> Core (Maybe (String, List String))
incCompile c s sourceFile = do
    cFile <- getTTCFileName sourceFile "c"
    oFile <- getTTCFileName sourceFile "o"
    cdata <- getIncCompileData False ANF
    let defs = anf cdata
    generateCSourceFile {withMain = False} defs cFile
    Just _ <- compileCObjectFile cFile oFile
      | Nothing => pure Nothing
    pure (Just (oFile, []))

export
compileExpr : UsePhase
           -> Ref Ctxt Defs
           -> Ref Syn SyntaxInfo
           -> (tmpDir : String)
           -> (outputDir : String)
           -> ClosedTerm
           -> (outfile : String)
           -> Core (Maybe String)
compileExpr ANF c s _ outputDir tm outfile = do
    sesh <- getSession
    if not (wholeProgram sesh) && (RefC `elem` incrementalCGs sesh)
       then compileExprInc c s outputDir tm outfile
       else do
         -- Warn when the user requested refc incremental builds but the CG
         -- was removed from incrementalCGs (most likely because the standard
         -- libraries have not yet been compiled with IDRIS2_INC_CGS=refc).
         mInc <- coreLift $ idrisGetEnv "IDRIS2_INC_CGS"
         -- Split on commas and whitespace so "refc" is matched as a whole
         -- token: IDRIS2_INC_CGS=refc, IDRIS2_INC_CGS=refc,chez, etc.
         -- Previously used isInfixOf which matched "not-refc" or "refc-foo".
         let cgs = maybe [] (words . pack . map (\c => if c == ',' then ' ' else c) . unpack) mInc
         let requestedInc = elem "refc" cgs
         when (requestedInc && not (wholeProgram sesh)) $
           coreLift $ putStrLn $
             "Note [refc]: incremental compilation requested but not active. " ++
             "The standard libraries must be compiled with IDRIS2_INC_CGS=refc " ++
             "before per-module .o files can be used (run: make libs IDRIS2_INC_CGS=refc)."
         compileExprWhole c s outputDir tm outfile

compileExpr _ _ _ _ _ _ _ = pure Nothing



export
executeExpr : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
              (execDir : String) -> ClosedTerm -> Core ()
executeExpr c s tmpDir tm = do
  do let outfile = "_tmp_refc"
     Just _ <- compileExpr ANF c s tmpDir tmpDir tm outfile
       | Nothing => do coreLift_ $ putStrLn "Error: failed to compile"
     coreLift_ $ system (tmpDir </> outfile)

export
codegenRefC : Codegen
codegenRefC = MkCG (compileExpr ANF) executeExpr (Just incCompile) (Just "o")
