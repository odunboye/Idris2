# RefC production validation

## Current measured status

Original hardening baseline, committed as bf0a2391 from a2a6b482, including the
local upstream port and ownership repairs. **All 47 then-existing RefC golden tests passed** in each mode on both macOS arm64
and local Docker Linux arm64:

- normal native execution;
- ASan + UBSan (Linux also passed with LeakSanitizer explicitly forced on);
- TSan.

All full gates rebuilt support/c and C fixtures as well as the RefC runtime.
The expanded cycle-finalizer and new ioref-race fixtures are included, not
skipped. These are bounded observations, not production certification.

Additional evidence:

- macOS: ioref-race, cycle-finalizer, concurrency, threads and cycle_stress each
  passed 20 repeated TSan runs after the final constructor-reuse repair.
- macOS: expanded finalizer/resurrection/shared-closure/join cases passed three
  repeated ASan/UBSan runs during development and the final full gates.
- Linux: standalone safepoint protocol passed 10 repeated TSan runs (10,000
  cycles, eight workers each), including registration-during-collection checks.
- Final Python syntax, shell syntax and git diff --check checks passed.

**Earlier safepoint timeout remains unclassified.** One earlier Linux TSan run
exceeded 60 seconds. It did not recur in the ten diagnostic runs; observed probe
times varied substantially under VM/compiler load (roughly 12–37 seconds).
Do not call the old timeout fixed or prove scheduler delay from this alone.
Timeouts still fail; the harness now records elapsed time, controller phase/cycle
via SIGUSR1, and Linux task wait states before terminating the process group.

GitHub Ubuntu x86_64 CI has not been dispatched. Windows, real WASM/bare-metal
execution and other architectures remain unvalidated. See LINUX_VALIDATION.md.

### Follow-up: stdin ownership (2026-10-31)

The proof-feed streaming snapshot test exposed a native getline-buffer leak.
Prelude.IO now marks idris2_getStr as RefC owned-string; the C fallback remains
unchanged. New stdin-owned covers CRLF, empty/Unicode input and EOF. The
callingConvention golden changed only four source-location comments (98 to 99),
not generated instructions or expected behavior.

All **48 current tests pass normally and with ASan/UBSan** on macOS arm64 and
Docker Linux arm64. Address gates instrument runtime/support dependencies;
Linux explicitly enables LeakSanitizer. Targeted stdin-owned/callingConvention
also pass TSan on both hosts, including the standalone safepoint probe. This
follow-up did not rerun all 48 under TSan; the earlier 47-test TSan baseline above
is separate evidence. Prelude/base were rebuilt after changing the binding.

### Follow-up: DEL/C1 C literals (2026-11-01)

The proof-first server's U+0085 non-trimming test exposed invalid generated C:
UCNs below U+00A0 are forbidden by C. The RefC string emitter now emits DEL as
one byte and U+0080..U+009F as UTF-8 C2/80..9F byte escapes, retaining literal
boundaries so following hexadecimal digits cannot be absorbed. New c1-strings
checks the entire range, raw output, decoded codepoints and character length.
Embedded NUL handling is not changed by this fix.

After rebuilding the fork compiler, **all 49 current golden tests pass normally
and with ASan/UBSan on macOS arm64**, with instrumented runtime/support fixtures
and the standalone safepoint probe. The earlier 48-test Linux and 47-test full
TSan evidence remains separate: neither Linux nor TSan was rerun for this new
literal-emission change. No x86_64/VPS qualification or compiler-correctness
proof is implied.

## Scoped callback validation

On macOS arm64, the callback and collector revision `9d3b6e7d` passed all
51 golden fixtures with a fresh runtime in normal, ASan/UBSan, and
TSan modes. Each run included the 10,000-cycle, eight-worker standalone
safepoint probe. Ten additional TSan rounds each passed that probe and
seven collector, callback, and thread fixtures. The new liveness case
observed eight finalizer invocations from deep rings while a worker
waited on a semaphore.

The concurrent callback fixture reproduced a TSan data race in
`Concurrent_invoke` on the baseline compiler. The revised fixture tests
concurrent first use, scalar and effectful callbacks, copied string
arguments and owned string results, and borrowed opaque pointers. It
also checks the diagnostic for a C-created thread and verifies that
a no-libffi build links without libffi and rejects callback invocation.

The Linux x86_64 [early candidate run](https://github.com/odunboye/Idris2/actions/runs/46519942185)
reported a second race during first use of `ffi_closure_alloc` in the system
libffi. RefC serializes trampoline allocation, preparation, and release
through one runtime lock across generated modules. The lock is released
before invoking C or Idris code.

The same run's standalone TSan probe reached its 120-second deadline
at cycle 4,660. The probe now pauses briefly between batches of worker
increments to leave CPU time for the controller on oversubscribed
runners. It retains eight workers, 10,000 cycles, and the same timeout.
Timeout diagnostics include two time-separated progress samples, and a
timeout still fails the gate.

A subsequent Linux ASan/LeakSanitizer run reported leaked mutex and
IORef captures from two workers sharing a partially applied closure.
The direct `closure-concurrency` fixture reproduced the ownership
failure by observing 241 remaining references where only one was
expected. The last release of a copied-from closure now runs its
normal destructor. The unique-owner path still transfers the captures
to the new closure.

## Native qualification of b74b38b2

The native gates passed on both hosts using fresh runtime archives and source
headers. The Linux address job also enabled LeakSanitizer.

| Gate | macOS arm64 | Linux x86_64 |
| --- | --- | --- |
| Normal | 52/52 | 52/52 |
| ASan and UBSan | 52/52 | 52/52 |
| TSan | 52/52 | 52/52 |
| Extended TSan | 10 rounds, 80 fixture runs | 20 rounds, 160 fixture runs |
| Standalone safepoints during extended TSan | 10/10 | 20/20 |

The standalone probe performs 10,000 cycles with eight workers. The Linux
baseline reported 21 timeouts across the full and extended TSan jobs. The
paced probe passed on the qualified revision with the same deadline and
invariant checks. A forced short deadline on macOS produced two different
progress samples and still failed the gate. The native interop demo also ran
on the qualified macOS compiler.

[Linux qualification on b74b38b2](https://github.com/odunboye/Idris2/actions/runs/46523246067) ·
[Linux baseline on 60a23b1d](https://github.com/odunboye/Idris2/actions/runs/46515454579)

## Repeatable gate

From the fork root, with its compiler and required libraries already built:

```sh
python3 tests/refc/validate.py --all --instrument-dependencies
python3 tests/refc/validate.py --all --sanitizer address --instrument-dependencies
python3 tests/refc/validate.py --all --sanitizer thread --instrument-dependencies
python3 tests/refc/validate.py --sanitizer thread --instrument-dependencies \
  --repeat 20 ioref-race cycle-finalizer concurrency threads cycle_stress
python3 tests/refc/validate.py --safepoint-only --sanitizer thread --repeat 10
```

Requirements: Python 3, POSIX host, C compiler, ar, GMP/libffi development headers,
a built fork compiler, local prelude/base/network/contrib libraries, and
compatible installed package metadata for fixtures using -p. Homebrew paths are
detected on macOS. TEST_IDRIS2_DATA and NAME_VERSION are set for standalone
prefix-hygiene testing. Linux staging details are in LINUX_VALIDATION.md.

The gate builds an isolated runtime archive, prioritizes source headers, and
passes the archive explicitly to the compiler. no-gmp gets a separate matching
runtime. --instrument-dependencies additionally rebuilds support/c in temporary
storage and routes fixture C compiles through the instrumented compiler wrapper.
Fixture makefiles are forced to rebuild when switching sanitizer modes. Global
host packages/runtime installations are not replaced.

Golden stdout must match; unexpected stderr and nonzero exits fail. GCC gets
-fno-var-tracking-assignments to avoid an informational debug-variable tracking
limit note for enormous generated functions. Line/stack debug info and all
sanitizer checks remain enabled; leak/race/UB reports are NOT suppressed.
Linux address mode forces detect_leaks=1 and a nonzero leak exit code, rather
than inheriting ambient options that could silently disable checks.

--all discovers non-underscore directories with run files (48 currently). The
embedded fixture checks native compilation with feature flags; crossCompile
uses a fake compiler to check flag plumbing. Neither certifies target execution.

## What the broader checks exposed and repaired

1. Narrow string casts clamped instead of following modular primitive semantics.
2. Struct primitives consumed borrowed arguments without caller retains.
3. Signed machine arithmetic, negative left shifts and floating casts invoked UB.
4. Main was not registered as a mutator, producing a TSan collector/header race;
   new mutators could also enter during an active collection.
5. Finalizers received transferred pointer wrappers and some paths released them
   twice, while a handwritten iterator finalizer failed to consume its wrapper.
6. Malloc-owned string returns were copied without releasing raw storage. Added
   an explicit RefC owned-string annotation; borrowed/static strings stay safe.
7. Scalar libffi callback result boxes were never released.
8. External primitive ignored/borrowed arguments leaked their last references,
   masking real cycle-collector execution. Added an explicit ownership table.
9. Collector DFS freed shared children before later edges visited them. Discovery
   and reclamation are now separate.
10. Cyclic callbacks tried to run on trial-deleted objects and could self-park.
    Restore/pin candidates, detach finalizers, resume mutators for callbacks,
    then unpin and rescan; resurrection and fork/join cases now have regressions.
11. Small Integer representation and collector colours shared header bits.
    Representation now uses bit 7 independently of collector bits 0..2.
12. Constructor reuse overwrote unused owned fields without releasing them.
    Extracted fields now detach from the shell before cleanup/polls, and freed
    buffered reuse shells leave the candidate list. Erased constructors also
    clean up last-owned computed arguments.
13. IORef/array publication lacked the lock shared by readers' load+retain.
    Lock exchange only, then release displaced values outside the lock.
14. Network resolver and receive-result allocations were not fully freed; IPv4
    result strings need explicit owned-string handling. Port formatting is bounded.
15. Strict Linux C11 builds needed POSIX mutex declarations; embedded checks must
    exclude benchmarks, matching the runtime Makefile.

See OWNERSHIP.md for the caller/callee table, finalization invariants and ABI
warning. In particular, **rebuild/install headers and runtime archives together**:
the small-integer flag layout changed. Tests use fresh artifacts; mixed-version
installed headers or objects are not safe.

## Additional qualification

The verified native scope covers macOS arm64 and Linux x86_64, including the
same-thread, call-scoped C callback contract. Windows, real WASM, and
bare-metal execution require their own gates. Further work includes profiling
collector overhead, extending deep-graph and blocking workloads, and auditing
IPv6, zero-length network paths, and cross-backend numeric edge cases.
