# `_cycle_stress` — concurrent cycle-collector stress test

This directory is an **intentionally skipped** test (underscore prefix
plus no `run` file — both mechanisms cause `testsInDir` in
`libs/test/Test/Golden.idr` to omit it from the suite).  It exists as a
reproducer for an open bug in the RefC backend's concurrent
cycle-collector path and as a regression guard for the eventual fix.

## What it does

`input.idr` builds a shared list of 500 self-referential `IORef Tree`
cycles tagged `1..500`.  Sixteen worker threads then concurrently walk
the shared list, read each element's tag, and accumulate `tag + 1` into
a per-thread `IORef`.  The per-thread totals are folded into a shared
total under a mutex only at the tail of each worker.

Per thread: `sum_{n=1..500} (n + 1) = 125750`.
Total: `16 * 125750 = 2012000`.

## What it exercises

Every `readIORef` on a cyclic object produces a transient
`idris2_newReference` / `idris2_removeReference` pair on a `Node`
constructor that was previously buffered in `cc_roots` by
`possibleCycleRoot`.  With 16 threads racing, this exercises:

- concurrent `cc_roots_push` (realloc + length increment)
- concurrent flips of the `BUFFERED` / `COLOUR` header bits
- mutator `atomic_fetch_sub` on refcounts racing with the collector's
  Phase 1 `markGrey` `CC_CHILD_DEC` trial decrement
- mutator reads of `ioref->v` racing with another thread's
  `writeIORef` (old-value free)

Thread-safety audit **step 3** (`cc_mutex` added in commit `b5ba4d43`
on `fix/refc-gaps`) addresses the first two: `cc_roots` structure and
header-bit integrity are now serialized.

## Empirical status (2026-04-24, macOS/aarch64, Apple M-series)

Against step 3 this test crashes consistently — SIGSEGV / SIGBUS /
SIGABRT / SIGTRAP, roughly 10/10 runs with 16 threads, 5/5 runs even
with just 2 threads, 0/5 runs with 1 thread.  A previous handoff memory
(since superseded) claimed "passes 50/50 runs both before and after
step 3"; that claim was incorrect and this test demonstrates it.

With a local experiment that wraps `idris2_newReference` and the full
body of `idris2_removeReference` in the existing recursive `cc_mutex`
(preserved in `git stash@{0}` on `fix/refc-gaps`), pass rate rises to
~3/10 but the test still crashes.  That rules out "mutator-vs-collector
refcount race" as the sole remaining issue.

## Why step 3's mutex is necessary but not sufficient

Bacon-Rajan trial-deletion assumes refcounts are **quiescent** across
Phase 1 (MarkGrey), Phase 2 (Scan), and Phase 3 (CollectRoots /
CollectWhite).  A recursive mutex wrapping the individual refcount
operations does not achieve quiescence, because:

1. `prim__readIORef` is defined (see `support/refc/prim.h`) as
   `idris2_newReference(((Value_IORef *)ioref)->v)`.  The load of
   `ioref->v` (a raw `Value *`) happens **before** the increment and
   outside any lock.  A concurrent `writeIORef` on the same IORef can
   replace `ioref->v` and call `idris2_removeReference` on the old
   value; the reader then returns — and subsequently dereferences — a
   freed pointer, lock or no lock on the rc increment itself.
2. `writeIORef` itself is a non-atomic RMW:
   `old = ioref->v; ioref->v = new; removeReference(old)`.  Two
   concurrent writers can both read the same `old`, both write their
   `new`, and both call `removeReference(old)` — one is a double-free.
3. Even if (1) and (2) are fixed, the mutator will typically hold a
   raw `Value *` *returned* from a `readIORef` across subsequent
   operations, and dereference it after releasing the lock.  If the
   collector runs in the interim (e.g. on another thread that crossed
   `CC_ROOTS_THRESHOLD`), it may mark that object WHITE and free it.

To make the collector safe against a multithreaded mutator, the
backend needs one of:

- **Stop-the-world** — a global readers/writer lock where every
  mutator pins the heap for its whole "touch a `Value *`" window, and
  the collector takes the writer lock for all three phases.
- **Epoch-based reclamation (RCU-style)** — collector defers frees
  until every mutator has crossed a quiescent point.
- **Per-object locks** on Value headers — too fine-grained, but an
  intermediate step (e.g. a lock on `Value_IORef` around the `v`
  read-modify-write) would unblock cases (1) and (2) above.

None of these are a small change.  Step 3's `cc_mutex` is still a
correct and necessary improvement (cc_roots integrity is non-negotiable
and was provably broken before).  It just isn't the complete fix.

## Promoting to a real runner test

Once the remaining race is fixed and the test is reliable on
macOS/aarch64 and Linux/x86_64:

1. Rename the directory: `_cycle_stress` → `cycle_stress`.
2. Add a `run` file mirroring `tests/refc/concurrency/run`, but passing
   `-p base` to the compiler (required for `System.Concurrency` and
   `Data.IORef`):

   ```sh
   . ../../testutils.sh

   idris2 --cg refc -p base -o cycle_stress input.idr
   $VALGRIND ./build/exec/cycle_stress
   ```
3. Add an `expected` file containing the four-line output:

   ```
   1/1: Building input (input.idr)
   got      = 2012000
   expected = 2012000
   PASS
   ```

## Running manually

```sh
cd tests/refc/_cycle_stress
idris2 --cg refc -p base -o cycle_stress input.idr
./build/exec/cycle_stress
```

Expected today: crashes most runs against HEAD `b5ba4d43`
(`fix/refc-gaps` after step 3).  Expected after the remaining
thread-safety fix: `PASS`, 10/10 runs.
