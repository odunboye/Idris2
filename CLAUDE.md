# Idris2 Dependent Type Rewrite Implementation

This document describes the dependent type rewrite implementation in this fork of Idris2.

## Overview

Upstream Idris2 documented a gap:
> `rewrite` doesn't yet work on dependent types

This implementation closes that gap with two key fixes:

1. **Auto-sym** - Automatically applies `sym` when the goal contains the RHS of the equality
2. **replaceWithUnify** - Uses unification to solve metas in argument-position rewrites

## Changes Made

### Core Implementation

#### 1. Auto-sym (`src/TTImp/Elab/Rewrite.idr`)

When `prf : lt = rt` and the goal contains `rt` (not `lt`), `rewrite prf` now automatically uses `sym prf`.

**Before:**
```idris
stripZero : (prf : n + 0 = n) -> Vect (n + 0) a -> Vect n a
stripZero prf xs = rewrite sym prf in xs  -- Had to write sym explicitly
```

**After:**
```idris
stripZero : (prf : n + 0 = n) -> Vect (n + 0) a -> Vect n a
stripZero prf xs = rewrite prf in xs  -- Auto-sym fires automatically
```

**Implementation details:**
- On the delayed elaboration retry (`delayed = True`), if forward search finds nothing, `elabRewrite` also searches for the RHS in the goal
- If found, wraps the proof in `sym` before building `rewrite__impl`
- Strategy 2 (delayed pass) handles this case

#### 2. replaceWithUnify (`src/Core/AutoSearch.idr`)

When `rewrite prf in xs` appears in function-argument position where the expected type contains an unsolved meta (e.g., `Vect (S ?k) a`), the old `replace'` couldn't match through the meta.

The new `replaceWithUnify` falls back to `unify`, which can solve the meta as a side effect.

**Example:**
```idris
myHead : {n : Nat} -> Vect (S n) a -> a
myHead (x :: _) = x

withMeta : (prf : n = S m) -> Vect n a -> a
withMeta prf xs = myHead (rewrite prf in xs)  -- ?k unified to m
```

**Implementation details:**
- When `replace'` (pure `convert`-based substitution) finds nothing
- `replaceWithUnify` tries `unify inTerm` against each sub-NF
- This can solve metas as a side effect

### Use Cases

The `use-cases/dependent-rewrite/` directory contains 8 modules demonstrating the fixes:

| Module | Demonstrates |
|--------|--------------|
| `RewriteBasics.idr` | Core `rewrite` mechanism, forward rewrite |
| `AutoSym.idr` | Auto-sym when goal contains RHS |
| `IndexRewriting.idr` | Rewriting type indices of Vect, Fin, Matrix |
| `ArgumentRewriting.idr` | `rewrite … in expr` in function-argument position |
| `InductiveProofs.idr` | Nat arithmetic, List lemmas, multi-rewrite chains |
| `VectProofs.idr` | Full Vect library: reverse, interleave, map fusion |
| `AdvancedChains.idr` | Multi-rewrite chains, RingBuf, merge sort |
| `Main.idr` | Entry point demonstrating all features |

**Build use-cases:**
```bash
cd use-cases/dependent-rewrite
idris2 --build dependent-rewrite.ipkg
./build/exec/dependent-rewrite
```

## Test Results

### Compiler Test Suite
- All 681 tests pass ✓
- New test: `tests/idris2/deprewrite/deprewrite001/` for dependent rewrite

### Use-Cases
All 8 modules type-check and build successfully:
```
1/8: Building InductiveProofs
2/8: Building ArgumentRewriting
3/8: Building IndexRewriting
4/8: Building AutoSym
5/8: Building RewriteBasics
6/8: Building AdvancedChains
7/8: Building VectProofs
8/8: Building Main
```

## Git History

Key commits in `fix-dep-rewrite` branch:

```
a43978e fix: resolve all 3 spurious test failures
5e699072 feat: replaceWithUnify — close the remaining dependent-rewrite gap
06b953e7 fix: goalHasDelayed — block auto-sym only on Delayed holes, not regular metas
314f20ea feat: dependent rewrite — auto-sym (sub-problem A) + het infrastructure (sub-problem B partial)
```

## Installation

The compiler is installed at `~/.idris2/bin/idris2`:

```bash
$ idris2 --version
Idris 2, version 0.8.0-a43978e38
```

## Known Issues

### LSP Status
The idris2-lsp server has version mismatches between LSP-lib source and installed version. This causes initialization failures.

**Workaround:** Use command-line compiler:
```bash
idris2 --check YourFile.idr
idris2 --build your-package.ipkg
```

**Impact:** The dependent rewrite implementation itself is fully functional. LSP fix is cosmetic.

## Key Patterns

| Pattern | Mechanism | Example |
|---------|-----------|---------|
| `rewrite prf in xs` forward | strategy 1 — `replace'` + `convert` | `coerce : m=n → Vect m a → Vect n a` |
| `rewrite prf in xs` when goal has RHS | strategy 2 — auto-sym + `replace'` | `stripZero : Vect (n+0) a → Vect n a` |
| `rewrite prf in f xs` argument position | strategy 2 + `replaceWithUnify` | `myHead (rewrite prf in xs)` |
| Sequential rewrites | strategies 1/2 per step | `multDistribLeft` (6 rewrites) |

## References

- Original gap documented in upstream Idris2
- Implementation: `src/TTImp/Elab/Rewrite.idr` (auto-sym)
- Implementation: `src/Core/AutoSearch.idr` (replaceWithUnify)
- Use-cases: `use-cases/dependent-rewrite/`

## Verification

To verify the implementation:

```bash
# 1. Check compiler version
idris2 --version  # Should show 0.8.0-a43978e38

# 2. Build use-cases
cd use-cases/dependent-rewrite
idris2 --build dependent-rewrite.ipkg

# 3. Run executable
./build/exec/dependent-rewrite

# 4. Check specific file
idris2 --check src/AutoSym.idr
```

All should complete without errors.

---

# RefC Backend Thread-Safety Fixes

This fork also contains a complete thread-safety overhaul of the RefC (reference-counted C) backend, independent of the dependent-rewrite work. The fixes live on branch `fix/refc-safepoints`.

## Problem Summary

The Bacon-Rajan cycle collector requires refcounts to be quiescent across its three phases (markGrey, scan, collectWhite). Concurrent mutators raced with the collector in three ways:

1. **Non-atomic IORef/array RMWs** — `writeIORef` was `old = v; v = new; remove(old)`, enabling concurrent writers to double-free `old`.
2. **possibleCycleRoot vs free race** — thread T0 (fetch_sub: 2→1) called `possibleCycleRoot` reading `elem->header.tag`; T1 (fetch_sub: 1→0) called `IDRIS2_FREE(elem)` concurrently. UAF.
3. **Raw `Value*` on the C stack across a collector window** — a mutator could hold an uncounted pointer while the collector trial-deleted it.

## Fixes Applied

### Phase 1: Atomic IORef/Array RMWs (`support/refc/prim.c`)
- `prim__writeIORef`: changed to `atomic_exchange` so displacement of old value is atomic
- `prim__arraySet`: same pattern
- `prim__readIORef` / `prim__arrayGet`: `cc_lock + atomic_load + newReference + cc_unlock` to prevent reader/writer torn reads

### Phase 2 & 3: Safepoint Infrastructure (`support/refc/safepoint.c`, `safepoint.h`)
Stop-the-world safepoints based on `pthread_cond_wait`. The collector calls `idris2_request_safepoint()` which waits for all mutator threads to park (at function-entry poll points injected by Phase 4 codegen). Addresses cause #3.

### Phase 4: Codegen Safepoint Poll Injection (`src/Compiler/RefC/RefC.idr`)
`idris2_safepoint_poll()` is emitted at the top of every generated function body. These are the only points where no raw uncounted `Value*` pointers live on the C stack.

### Post-Phase-4 Fix 1: Phantom Reference Bugs (`support/refc/prim.c`)
`prim__newIORef`, `prim__writeIORef`, `prim__arraySet` called `idris2_newReference()` on caller-transferred arguments (callee-consumes convention), creating a +1 that was never released. Removed the phantom bumps.

### Post-Phase-4 Fix 2: CC_LOCK-before-fetch_sub (`support/refc/memoryManagement.c`)
Acquire `CC_LOCK` **before** `atomic_fetch_sub` in `idris2_removeReference`. This serializes the "call possibleCycleRoot" vs "call IDRIS2_FREE" decisions — whichever thread acquires CC_LOCK first performs its fetch_sub first, so the two paths are mutually exclusive.

### Post-Phase-4 Fix 3: TSan Race on cc_roots_len (`support/refc/memoryManagement.c`)
`cc_roots_len` (written under CC_LOCK) was read without CC_LOCK in threshold checks. Fixed by declaring it `_Atomic size_t` in threaded builds; threshold reads use `atomic_load_explicit(..., memory_order_relaxed)` via `CC_ROOTS_LEN_HINT()`.

### Performance Fix: Leaf-Type Fast Path in `idris2_removeReference` (`support/refc/memoryManagement.c`)
Fix 2 (CC_LOCK-before-fetch_sub) imposed a ~24 ns lock cost on **every** `removeReference`, including leaf types (INT64, STRING, DOUBLE, etc.) that can never be cycle roots. Measured regression: `fib 40` went from 2.2s (no-lock baseline) to 4.0s (1.8x slowdown).

The fix: read `header.tag` **before** the `atomic_fetch_sub`, while the caller still holds their reference (rc ≥ 1, object alive). For non-cycle-candidate tags (INT64, STRING, DOUBLE, BITS32/64, INT32, INTEGER, BUFFER, POINTER), proceed lock-free — no `possibleCycleRoot` is ever called for these types, so the UAF race that CC_LOCK prevents cannot occur.

Measured impact after the fast path:
| | CC_LOCK-all | leaf fast path | NO_THREADS |
|---|---|---|---|
| Int64 `removeReference` | 36.5 ns | 12.7 ns | 12.8 ns |
| String `removeReference` | 54.4 ns | 29.1 ns | 32.4 ns |
| Constructor `removeReference` | 49.0 ns | 50.6 ns | 18.2 ns |
| `fib 40` end-to-end | 4.04s | ~2.8s | 2.23s |

Int64 and String are now back to baseline. The remaining gap for fib (~0.6s) is safepoint-poll overhead (not present in no-threads builds) — expected and acceptable.

## Test: `tests/refc/cycle_stress/`

16 worker threads concurrently walk 500 self-referential `IORef Tree` cycles. Expected output:

```
got      = 2012000
expected = 2012000
PASS
```

Result: 500/500 at -O2, 40/40 with ASAN, TSan reports zero data races.

## Key Design Decisions

- **CC_LOCK is a recursive per-thread mutex** (`PTHREAD_MUTEX_RECURSIVE`). Recursive `removeReference` calls (freeing children) re-enter without blocking.
- **Safepoints fire at generated function entry only** — never inside C runtime functions (which may hold raw `Value*` temporaries).
- **Election CAS (`cc_collect_in_progress`)** — prevents multiple threads from simultaneously calling `request_safepoint`, which would deadlock.
- **`idris2_removeRef_depth`** (thread-local) — prevents `collectCycles` from being triggered in the middle of recursive child freeing.
