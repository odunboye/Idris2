#include "safepoint.h"
#include "refc_util.h"

#ifndef IDRIS2_NO_THREADS

#include <pthread.h>
#include <stdatomic.h>

/* See safepoint.h for the protocol.  Implementation notes:
 *
 * State variables:
 *   - safepoint_requested: 0 = no safepoint pending; non-zero = collector
 *     has requested all mutators to park.  Read on every poll, so it
 *     lives in its own cache line in practice (negligible — only one
 *     writer, the collector).
 *   - mutator_count:       number of registered mutator threads.
 *   - parked_count:        number of mutators currently parked (slow
 *     path).  The collector waits for parked_count == mutator_count - 1
 *     (subtracting the collector thread itself).
 *
 * Synchronization:
 *   - safepoint_requested is atomic; mutators read with memory_order_acquire,
 *     the collector writes with memory_order_release.  This pairs with the
 *     pthread_mutex acquire/release inside park/unpark.
 *   - mutator_count and parked_count are guarded by sp_lock.  They could
 *     be atomics, but every transition is paired with a condvar
 *     signal/wait, so the lock cost is already paid.
 *   - sp_cv is broadcast by both the collector (on release) and parked
 *     mutators (on park) so each side can observe the other's progress.
 *
 * Lazy init via pthread_once: mutator_count starts at 0 even though the
 * main thread is "implicitly registered".  We track main-thread
 * registration via a pthread_key_t whose getspecific defaults to NULL.
 * On first call to any safepoint function, the per-thread slot is
 * checked; if NULL, the thread auto-registers and the destructor
 * unregisters on thread exit.
 */

atomic_int idris2_safepoint_requested = 0;

static int mutator_count = 0;
static int parked_count = 0;

/* sp_lock and sp_cv use C11 static initializers so they are valid from
 * program start.  This avoids an init-race window observed in the first
 * Phase 3 attempt (2026-04-25): with runtime pthread_mutex_init under
 * pthread_once, the very first pthread_mutex_lock from refc-codegen-linked
 * binaries faulted at the mutex's __sig offset, even though
 * pthread_mutex_init had returned 0.  Only the pthread_key (which has no
 * static-initializer form) still goes through pthread_once. */
static pthread_mutex_t sp_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t sp_cv = PTHREAD_COND_INITIALIZER;
static pthread_key_t sp_registered_key;
static pthread_once_t sp_once = PTHREAD_ONCE_INIT;

static void sp_thread_unregister_destructor(void *v);

static void sp_init(void) {
  IDRIS2_REFC_VERIFY(
      pthread_key_create(&sp_registered_key, sp_thread_unregister_destructor) ==
          0,
      "safepoint pthread_key_create failed");
}

/* Auto-register the calling thread if it hasn't already been registered.
 * Called at the top of every public function so callers don't have to
 * remember to register manually (they can if they want the predictable
 * cost). */
static void sp_ensure_registered(void) {
  pthread_once(&sp_once, sp_init);
  if (pthread_getspecific(sp_registered_key) == NULL) {
    /* Set the per-thread flag *before* incrementing the count so the
     * destructor's count-check sees the right state if we somehow
     * re-enter this path. */
    pthread_setspecific(sp_registered_key, (void *)1);
    pthread_mutex_lock(&sp_lock);
    mutator_count++;
    pthread_mutex_unlock(&sp_lock);
  }
}

/* pthread_key destructor: runs on thread exit (before stack reclaim).
 * Decrements mutator_count.  If the collector is currently waiting for
 * a safepoint, exiting threads are equivalent to "permanently parked"
 * — broadcast so the collector re-evaluates parked_count >=
 * mutator_count - 1. */
static void sp_thread_unregister_destructor(void *v) {
  (void)v;
  pthread_mutex_lock(&sp_lock);
  if (mutator_count > 0)
    mutator_count--;
  pthread_cond_broadcast(&sp_cv);
  pthread_mutex_unlock(&sp_lock);
}

void idris2_safepoint_register_mutator(void) { sp_ensure_registered(); }

void idris2_safepoint_unregister_mutator(void) {
  pthread_once(&sp_once, sp_init);
  if (pthread_getspecific(sp_registered_key) != NULL) {
    pthread_setspecific(sp_registered_key, NULL);
    sp_thread_unregister_destructor(NULL);
  }
}

/* Slow path called by the inline poll when safepoint_requested is set.
 * The mutator parks itself: increments parked_count, signals the
 * collector, and waits on sp_cv until safepoint_requested goes back to
 * zero.  Re-checks the flag inside the lock to handle the
 * race where it was cleared between the poll's load and the lock
 * acquisition. */
void idris2_safepoint_park(void) {
  sp_ensure_registered();
  pthread_mutex_lock(&sp_lock);
  /* Re-check under the lock — the request may have been released
   * between the poll's atomic_load and our lock acquire, in which case
   * we must not park (we'd never wake). */
  if (atomic_load_explicit(&idris2_safepoint_requested,
                           memory_order_acquire) != 0) {
    parked_count++;
    /* Wake the collector so it can evaluate parked_count >=
     * mutator_count - 1. */
    pthread_cond_broadcast(&sp_cv);
    while (atomic_load_explicit(&idris2_safepoint_requested,
                                memory_order_acquire) != 0) {
      pthread_cond_wait(&sp_cv, &sp_lock);
    }
    parked_count--;
    /* Wake the collector waiting in idris2_release_safepoint for
     * parked_count to drain to 0.  Without this drain-wait, a tight
     * request/release loop can starve a worker: it wakes from cycle N's
     * release broadcast, but before it reacquires sp_lock the
     * collector has started cycle N+1 (flag=1 again).  The worker then
     * re-checks the flag, stays in the while loop, and never
     * decrements parked_count.  Across many cycles whichever worker
     * keeps losing this race never advances. */
    if (parked_count == 0)
      pthread_cond_broadcast(&sp_cv);
  }
  pthread_mutex_unlock(&sp_lock);
}

/* Treat blocking primitives as parked: bump parked_count, set the
 * registered slot to a different sentinel so the destructor doesn't
 * double-count, then on resume decrement.  No condvar interaction
 * needed — the collector polls parked_count under sp_lock.
 *
 * Phase 2 ships the API; codegen + collector wiring in Phase 3. */
void idris2_safepoint_park_for_blocking(void) {
  sp_ensure_registered();
  pthread_mutex_lock(&sp_lock);
  parked_count++;
  pthread_cond_broadcast(&sp_cv);
  pthread_mutex_unlock(&sp_lock);
}

void idris2_safepoint_unpark_after_blocking(void) {
  pthread_mutex_lock(&sp_lock);
  /* If a safepoint is in progress, wait for it to clear before
   * un-parking — otherwise we'd return from a "blocking" call into the
   * middle of a stop-the-world window with raw Value*s in hand. */
  while (atomic_load_explicit(&idris2_safepoint_requested,
                              memory_order_acquire) != 0) {
    pthread_cond_wait(&sp_cv, &sp_lock);
  }
  if (parked_count > 0)
    parked_count--;
  pthread_mutex_unlock(&sp_lock);
}

/* Collector entry point.  Sets the request flag and waits for every
 * other registered mutator to park.  The collector itself counts as a
 * mutator (it auto-registered when it called this function), so the
 * target is parked_count == mutator_count - 1. */
void idris2_request_safepoint(void) {
  sp_ensure_registered();
  pthread_mutex_lock(&sp_lock);
  atomic_store_explicit(&idris2_safepoint_requested, 1, memory_order_release);
  /* Wake any mutator currently in cond_wait inside park (e.g. for
   * unpark_after_blocking) so it re-checks the flag. */
  pthread_cond_broadcast(&sp_cv);
  while (parked_count < mutator_count - 1) {
    pthread_cond_wait(&sp_cv, &sp_lock);
  }
  pthread_mutex_unlock(&sp_lock);
}

void idris2_release_safepoint(void) {
  pthread_mutex_lock(&sp_lock);
  atomic_store_explicit(&idris2_safepoint_requested, 0, memory_order_release);
  pthread_cond_broadcast(&sp_cv);
  /* Wait for every parked mutator to observe the cleared flag and
   * decrement parked_count before returning.  Without this drain, a
   * subsequent request_safepoint can re-set the flag while a worker is
   * still in cond_wait between cycles, leaving its parked_count++
   * unmatched and eventually starving it.  This is the dual of
   * request_safepoint waiting for parked_count to reach mutator_count-1
   * on the way in. */
  while (parked_count > 0) {
    pthread_cond_wait(&sp_cv, &sp_lock);
  }
  pthread_mutex_unlock(&sp_lock);
}

int idris2_safepoint_test_get_mutator_count(void) {
  pthread_mutex_lock(&sp_lock);
  int v = mutator_count;
  pthread_mutex_unlock(&sp_lock);
  return v;
}

int idris2_safepoint_test_get_parked_count(void) {
  pthread_mutex_lock(&sp_lock);
  int v = parked_count;
  pthread_mutex_unlock(&sp_lock);
  return v;
}

#else /* IDRIS2_NO_THREADS */

void idris2_safepoint_register_mutator(void) {}
void idris2_safepoint_unregister_mutator(void) {}
void idris2_safepoint_park(void) {}
void idris2_safepoint_park_for_blocking(void) {}
void idris2_safepoint_unpark_after_blocking(void) {}
void idris2_request_safepoint(void) {}
void idris2_release_safepoint(void) {}
int idris2_safepoint_test_get_mutator_count(void) { return 1; }
int idris2_safepoint_test_get_parked_count(void) { return 0; }

#endif /* IDRIS2_NO_THREADS */
