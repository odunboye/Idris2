/* Standalone safepoint protocol test for support/refc/safepoint.c.
 *
 * This test does NOT exercise the cycle collector or any Idris-emitted
 * code.  It pokes the safepoint API directly to verify protocol
 * invariants:
 *
 *   1. After idris2_request_safepoint() returns, every other registered
 *      mutator is parked (parked_count == mutator_count - 1).
 *   2. While a safepoint is active, no other mutator is making
 *      progress past its safepoint_poll.
 *   3. After idris2_release_safepoint(), parked mutators resume.
 *   4. The protocol survives many request/release cycles without
 *      deadlock or count drift.
 *
 * Build:
 *   cc -O2 -fsanitize=thread -I../../support/refc test_safepoint.c \
 *      ../../support/refc/safepoint.c -lpthread -o test_safepoint
 * Run:
 *   ./test_safepoint            # expect "PASS" and exit 0
 *
 * The test is not part of the golden-test runner (no run/expected
 * files, underscore-prefixed dir) — it's a developer-only harness for
 * Phase 2 of the safepoints plan.
 */

#include "safepoint.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define WORKERS 8
#define CYCLES 10000

/* Workers loop polling.  They never park voluntarily — only via the
 * collector's request.  progress[] increments after each iteration so
 * we can verify they make progress between safepoints (not just at the
 * very end).  stop is set by the controller to terminate the workers
 * after the cycles finish. */
static atomic_int progress[WORKERS];
static atomic_int stop = 0;

static void *worker(void *arg) {
  int id = (int)(intptr_t)arg;
  idris2_safepoint_register_mutator();
  while (atomic_load_explicit(&stop, memory_order_relaxed) == 0) {
    idris2_safepoint_poll();
    atomic_fetch_add_explicit(&progress[id], 1, memory_order_relaxed);
  }
  idris2_safepoint_unregister_mutator();
  return NULL;
}

static void fail(const char *msg) {
  fprintf(stderr, "FAIL: %s\n", msg);
  exit(1);
}

int main(void) {
  /* Main thread is the controller and also a registered mutator
   * (auto-registered on first call).  After the workers spawn, total
   * registered = WORKERS + 1; the safepoint target is parked_count ==
   * mutator_count - 1 = WORKERS. */
  idris2_safepoint_register_mutator();

  pthread_t threads[WORKERS];
  for (int i = 0; i < WORKERS; i++) {
    int r = pthread_create(&threads[i], NULL, worker, (void *)(intptr_t)i);
    if (r != 0) fail("pthread_create");
  }

  /* Wait for all workers to register before starting the cycle loop —
   * otherwise the first request_safepoint might see a smaller mutator
   * count than expected.  We poll mutator_count rather than sleep. */
  for (int spins = 0; spins < 10000; spins++) {
    if (idris2_safepoint_test_get_mutator_count() == WORKERS + 1) break;
    usleep(100);
  }
  if (idris2_safepoint_test_get_mutator_count() != WORKERS + 1)
    fail("workers did not register in time");

  /* The protocol cycle.  After each request, every worker should be
   * parked; after each release, they should make progress. */
  for (int c = 0; c < CYCLES; c++) {
    /* Snapshot progress so we can verify it advances between
     * request/release windows. */
    int before[WORKERS];
    for (int i = 0; i < WORKERS; i++)
      before[i] = atomic_load_explicit(&progress[i], memory_order_relaxed);

    idris2_request_safepoint();
    /* All other mutators must be parked. */
    int parked = idris2_safepoint_test_get_parked_count();
    int total = idris2_safepoint_test_get_mutator_count();
    if (parked != total - 1) {
      fprintf(stderr, "cycle %d: parked=%d total=%d expected parked=%d\n", c,
              parked, total, total - 1);
      fail("safepoint did not park all workers");
    }

    /* Snapshot progress under the safepoint.  We don't strictly require
     * progress[i] not to advance (a worker might tick once between the
     * poll's flag-check and the lock acquire inside park), but it
     * should be stable across two reads under the safepoint. */
    int mid[WORKERS];
    for (int i = 0; i < WORKERS; i++)
      mid[i] = atomic_load_explicit(&progress[i], memory_order_relaxed);
    /* Brief delay then re-read.  No worker should have made progress
     * because they're all parked inside cond_wait. */
    usleep(50);
    for (int i = 0; i < WORKERS; i++) {
      int now = atomic_load_explicit(&progress[i], memory_order_relaxed);
      if (now != mid[i]) {
        fprintf(stderr, "cycle %d worker %d: progress %d->%d under safepoint\n",
                c, i, mid[i], now);
        fail("worker made progress while parked");
      }
    }

    idris2_release_safepoint();

    /* After release, each worker must eventually advance.  Spin briefly
     * waiting for at least one tick from each. */
    for (int i = 0; i < WORKERS; i++) {
      for (int spins = 0; spins < 10000; spins++) {
        if (atomic_load_explicit(&progress[i], memory_order_relaxed) >
            before[i])
          break;
        if (spins == 9999) {
          fprintf(stderr,
                  "cycle %d worker %d: no progress after release (was %d)\n", c,
                  i, before[i]);
          fail("worker stuck after safepoint release");
        }
      }
    }
  }

  atomic_store_explicit(&stop, 1, memory_order_relaxed);
  for (int i = 0; i < WORKERS; i++) {
    pthread_join(threads[i], NULL);
  }

  /* After all workers join, mutator_count should return to 1
   * (just the main thread). */
  int final = idris2_safepoint_test_get_mutator_count();
  if (final != 1) {
    fprintf(stderr, "final mutator_count=%d expected 1\n", final);
    fail("destructors did not decrement mutator_count");
  }

  printf("PASS (%d cycles x %d workers)\n", CYCLES, WORKERS);
  return 0;
}
