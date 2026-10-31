# Cycle finalizer ownership regression

The original case closes this cycle:

    anchor IORef -> Just managed GCAnyPtr -> finalizer closure -> anchor

An external counter verifies exactly-once finalization across two explicit
collections. The callback reads its captured graph; it must not see reclaimed
objects. Additional cases cover resurrection into a live IORef, shared finalizer
closures/captured graphs, and a finalizer that forks and joins a worker.

This originally reported 0/0: leaked external-primitive arguments kept the graph
alive. Correct ownership exposed collector traversal/free-order, callback
safepoint and integer-header-bit bugs. The current cases pass bounded ASan/UBSan
runs after those repairs. See ../OWNERSHIP.md and ../VALIDATION.md for invariants,
measured evidence and remaining limits. Do not change expectations or skip this
fixture to hide failures.

    python3 tests/refc/validate.py --sanitizer address --instrument-dependencies cycle-finalizer
