# Linux RefC validation

## Latest results

Local Docker **Linux aarch64**, using a copy of the patched working tree:

| Gate (instrumented dependencies) | Result |
| --- | --- |
| Normal, complete suite | 47/47 passed |
| ASan + UBSan + explicitly enabled Linux LeakSanitizer, complete suite | 47/47 passed |
| TSan, complete suite | 47/47 passed |
| Standalone safepoints under TSan, 10 repetitions | 10/10 passed |

Each protocol repetition ran 10,000 request/release cycles with eight workers
plus the late-registration check. These are real local Linux results, NOT a
GitHub x86_64 CI run, leak-freedom proof or cross-architecture certification.

An earlier protocol run timed out at 60 seconds. Later diagnostic repetitions
passed with substantially variable runtimes (roughly 12–37 seconds). That does
not establish why the earlier timeout occurred. Timeout remains a failure; new
diagnostics capture phase/cycle and Linux wait states if it recurs.

## Environment and bootstrap

Container: idris2-refc-validation-local, based on the existing local
stellar-net-linux-chez image. Source was copied without host mounts or .git;
the compiler reports 0.8.0 without a commit suffix. The copied working tree is
based on a2a6b482 plus the local patches. Compiler and libraries were built on
Linux, not copied as macOS executables. Generated main was checked for mutator
registration. GMP headers were present; libffi-dev was installed in-container.

The checked-in seed compiler cannot parse irrelevant Pi binders in Data.Squash.
The manual staged bootstrap temporarily omitted only that module from the seed
base package, built the fork compiler, restored base.ipkg, and rebuilt the full
current base. libs/papers also has unrelated typechecking failures, so this
exercise builds RefC prerequisites rather than claiming a complete repository
build. Compatible current prelude/base/linear/network/contrib package metadata
was installed only into the isolated bootstrap-build prefix.

bootstrap-ci.sh implements this staging for clean CI. bootstrap-stage2.sh accepts
IDRIS2_BOOTSTRAP_TARGETS, retaining all as the normal default; RefC CI selects
its prerequisite libraries rather than papers. The final scripted route has not
been exercised from scratch or dispatched on GitHub; local validation used its
steps manually while diagnosing bootstrap issues.

Standalone testutils needs NAME_VERSION when a prefix is set. The gate derives
it from --libdir. Old seed TTCs are incompatible with the current compiler even
if their .ipkg metadata exists; IDRIS2_PATH alone is insufficient for -p tests.

Environment for this container:

    export IDRIS2_PREFIX=/work/idris2/bootstrap-build
    export IDRIS2_DATA=/work/idris2/support

Commands:

    python3 tests/refc/validate.py --all --instrument-dependencies
    python3 tests/refc/validate.py --all --sanitizer address --instrument-dependencies
    python3 tests/refc/validate.py --all --sanitizer thread --instrument-dependencies
    python3 tests/refc/validate.py --safepoint-only --sanitizer thread --repeat 10

## Earlier failures and why they mattered

The first corrected normal run passed 45/46; cyclic finalizers reported 0/0.
The first complete sanitizer run passed 33/46: twelve leaking fixtures and one
strict stderr failure from GCC's debug-variable tracking informational note.

Those leaks exposed ownership defects in fastPack/fastConcat/getBufferString,
callback result wrappers, iterator finalizers, IORef/array primitive callers,
constructor reuse, network getaddrinfo, receive-result structs and IPv4 strings.
Correct cleanup then exposed real collector traversal/finalization/integer-tag
bugs previously hidden by leaks. See OWNERSHIP.md for the repaired invariants.

Strict C11 also exposed missing POSIX recursive-mutex declarations and a
benchmark incorrectly included in runtime compilation checks. GCC's optional
variable-tracking pass is disabled in validation; sanitizer and leak checks are
not disabled. All original failure fixtures remain enabled.

## Evidence and limitations

Final logs copied to host /tmp:

- refc-linux-final47-normal.log
- refc-linux-final47-asan.log
- refc-linux-final47-forced-lsan.log
- refc-linux-final47-tsan.log
- refc-linux-protocol-diagnostic.log

Container is retained, stopped, for follow-up. The GitHub workflow targets
Ubuntu 24.04 x86_64 and adds 20 repeated ownership/concurrency stress runs even
if the full gate fails. It still needs an actual GitHub run. No publication,
commits, pushes or global host installs were performed.
