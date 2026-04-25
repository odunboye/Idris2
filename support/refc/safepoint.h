#pragma once

#include "idris2_config.h"

/* Stop-the-world safepoint protocol for the RefC cycle collector.
 *
 * Background: The Bacon-Rajan trial-deletion cycle collector requires
 * refcounts to be quiescent across its three phases (markGrey, scan,
 * collectWhite).  Mutators that race against the collector — even
 * with cc_mutex serializing individual rc ops — can hold raw Value *
 * across a lock-release boundary and dereference freed memory when the
 * collector frees the object.  See project_refc_wave12_followup.md
 * cause #3.
 *
 * The standard answer (HotSpot, Go, .NET, V8) is safepoints: the
 * collector requests all mutator threads to pause at a "safe" point,
 * waits until they have, runs collection in isolation, then releases
 * them.  This file is the runtime infrastructure; collector wiring
 * lives in memoryManagement.c, and the codegen injects polls.
 *
 * Mutator obligations:
 *   - Call idris2_safepoint_register_mutator() before doing anything
 *     that touches the heap (the main thread is auto-registered on
 *     first use; spawned threads must register on entry).
 *   - Call idris2_safepoint_unregister_mutator() before exiting the
 *     thread.  refc_thread_entry uses a pthread_key_t destructor to
 *     guarantee this even on abnormal exit.
 *   - Call idris2_safepoint_poll() at "safe points" — places where
 *     no live raw Value * is held in C-temporaries.  In RefC the
 *     codegen places polls at function entry (Phase 4 will tune
 *     these).  Currently no polls fire from generated code.
 *   - Long-running blocking primitives (threadWait, semaphoreWait,
 *     file I/O) should bracket the blocking syscall with
 *     idris2_safepoint_park_for_blocking() / _unpark_after_blocking()
 *     so the collector sees them as parked.  TODO Phase 3.
 *
 * Collector obligations:
 *   - idris2_request_safepoint() before reading/writing any
 *     mutator-shared structure (cc_roots, refcounts).  Blocks until
 *     all other mutators are parked.
 *   - idris2_release_safepoint() at the end of the protected region.
 *
 * Initialization is lazy via pthread_once on first call, so this
 * library is safe to call from constructors and from the main
 * thread before any explicit init.
 *
 * IDRIS2_NO_THREADS: all functions become no-ops, mutator_count and
 * polling vanish, and the cycle collector runs synchronously as
 * before.
 */

#ifdef __cplusplus
extern "C" {
#endif

/* Mutator registration.  Call once per mutator thread before doing
 * heap work; once per mutator thread on exit.  The main thread is
 * auto-registered on first call to any safepoint function. */
void idris2_safepoint_register_mutator(void);
void idris2_safepoint_unregister_mutator(void);

/* Hot path for mutators.  Inlined: one relaxed atomic load + branch.
 * Defined in the header so codegen-emitted polls can be inlined. */
void idris2_safepoint_park(void); /* slow path, defined in safepoint.c */

/* Bracket a known-blocking primitive (threadWait, file I/O) so the
 * collector treats the thread as parked for the duration.  Without
 * these the collector would block waiting for a thread that is itself
 * blocked, deadlocking the program.
 *
 * Phase 2 ships these as no-ops for IDRIS2_NO_THREADS only; live
 * implementations land in Phase 3 alongside collector wiring. */
void idris2_safepoint_park_for_blocking(void);
void idris2_safepoint_unpark_after_blocking(void);

/* Collector-side API.  Called from idris2_collectCycles in Phase 3. */
void idris2_request_safepoint(void);
void idris2_release_safepoint(void);

/* For the inline fast-path poll.  Mutators that have polled recently
 * should not pay the cost of an indirect call; expose the
 * safepoint_requested flag so idris2_safepoint_poll can be a static
 * inline function in this header. */
#ifndef IDRIS2_NO_THREADS
#include <stdatomic.h>
extern atomic_int idris2_safepoint_requested;

static inline void idris2_safepoint_poll(void) {
  if (atomic_load_explicit(&idris2_safepoint_requested,
                           memory_order_acquire) != 0) {
    idris2_safepoint_park();
  }
}
#else
static inline void idris2_safepoint_poll(void) {}
#endif

/* Test/diagnostic helpers — exposed for the standalone safepoint test
 * harness to assert protocol invariants.  Not for production use. */
int idris2_safepoint_test_get_mutator_count(void);
int idris2_safepoint_test_get_parked_count(void);

#ifdef __cplusplus
}
#endif
