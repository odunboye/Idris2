# Idris 2 Mixfix Preprocessor Library

A library for Agda-style mixfix operator support in Idris 2.

## What are Mixfix Operators?

Mixfix operators allow defining operators with keywords interspersed with arguments:

```idris
infixr 0 if_then_else_

if_then_else_ : Bool -> Lazy a -> Lazy a -> a
if_then_else_ True t _ = t
if_then_else_ False _ f = f

-- Use naturally:
result = if True then 1 else 2

-- Instead of:
result = if_then_else_ True 1 2
```

## Current Status

### ✅ What Works

| Feature | Status | Example |
|---------|--------|---------|
| Scan declarations | ✅ | Detects `infixr 0 if_then_else_` |
| Parse operator names | ✅ | `if_then_else_` → `[Kw "if", Hole, Kw "then", Hole, Kw "else", Hole]` |
| Simple transformation | ✅ | `if True then 1 else 2` → `if_then_else_ True 1 2` |

### ⚠️ Limitations

| Limitation | Example | Issue |
|------------|---------|-------|
| Nested mixfix | `if True then if False then 1 else 2 else 3` | Inner mixfix not fully transformed |
| Operator precedence | `if True then 1 + 2 else 3 + 4` | Groups wrong: `if_then_else_ True 1 + 2 3 + 4` |
| Lambda lifting | `for x in xs do f x` | `x` not converted to `\x => ...` |

## Installation

```bash
cd libs/mixfix
idris2 --build mixfix.ipkg
```

## Usage

### CLI Tool

```bash
# Debug: show detected operators
./build/exec/mixfix-preprocess --debug input.idr

# Transform file
./build/exec/mixfix-preprocess input.idr output.idr
```

### As a Library

```idris
import Language.Mixfix

-- Detect mixfix operators
let ops = scanMixfixDecls source

-- Transform source (basic transformation)
let output = preprocess source
```

## Example

**Input:**
```idris
infixr 0 if_then_else_

if_then_else_ : Bool -> Lazy a -> Lazy a -> a
if_then_else_ True t _ = t
if_then_else_ False _ f = f

result : Nat
result = if True then 1 else 2
```

**Output:**
```idris
infixr 0 if_then_else_

if_then_else_ : Bool -> Lazy a -> Lazy a -> a
if_then_else_ True t _ = t
if_then_else_ False _ f = f

result : Nat
result = if_then_else_ True 1 2
```

## Architecture

```
Source Code
    │
    ▼
┌─────────────────────────────────────┐
│ scanMixfixDecls                     │
│ • Parse fixity lines                │
│ • Detect mixfix patterns            │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ transformSingleLine                  │
│ • Find keyword patterns             │
│ • Extract arguments                 │
│ • Build function call               │
└─────────────────────────────────────┘
    │
    ▼
Transformed Source
```

## Technical Notes

### Idris 2 Parser Quirk

The library encountered a parsing quirk in Idris 2 where functions with multiple
`List String` arguments and direct pattern matching fail to parse. We work around
this by using case expressions:

```idris
-- This fails to parse:
myFunc : List String -> List String -> List String -> Maybe String
myFunc ops prefix [] = Nothing
myFunc ops prefix (x :: xs) = Just x

-- This works:
myFunc : List String -> List String -> List String -> Maybe String
myFunc ops prefix ws = case ws of
  [] => Nothing
  (x :: xs) => Just x
```

## Future Work

1. **Proper expression parsing** - Handle brackets, parens correctly
2. **Lambda lifting** - Convert `for x in xs do f x` to `for_in_do_ xs (\x => f x)`
3. **Operator precedence** - Respect operator precedence rules
4. **Nested mixfix** - Handle nested mixfix expressions properly
5. **elab-util integration** - Use elaborator reflection for compile-time transformation

## License

MIT
