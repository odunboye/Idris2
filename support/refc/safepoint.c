#include "safepoint.h"
#include "refc_util.h"

#ifndef IDRIS2_NO_THREADS

#include <pthread.h>
#include <stdatomic.h>

/* See safepoint.h for the protocol.  Implementation notes:
 *
 * State variables:
 *   - safepoint_requested: 0 = no safepoint pending; non-zero = collector
 *     has requested all mutators to park.
 *   - mutator_count:       number of registered mutator threads.
 *   - poll_parked_count:   mutators parked via idris2_safepoint_park()
 *     (the inline poll slow-path).  These threads are in a cond_wait loop
 *     inside sp_lock, so they react to broadcasts immediately.
 *   - blocking_parked_count: mutators parked via park_for_blocking(), i.e.
 *     about to enter or currently inside a blocking syscall (pthread_join,
 *     pthread_mutex_lock, etc.).  These threads are NOT in a cond_wait;
 *     they unpark only when the syscall returns and unpark_after_blocking
 *     is called.
 *
 * Why the split?  release_safepoint must drain poll_parked_count to 0
 * before returning, otherwise a tight request/release cycle can leave a
 * poll-parked worker permanently stuck in its cond_wait (it wakes, sees
 * the new safepoint flag, re-parks, and parked_count is never decremented).
 * But blocking-parked workers cannot respond to the drain broadcast because
 * they are blocked in a syscall.  Counting them in the drain-wait would
 * deadlock: collector waits for parked_count==0, blocked thread can't
 * decrement it until its syscall returns, syscall can't return because the
 * collector holds the safepoint and (indirectly) the resources.
 * Solution: maintain separate counters; request_safepoint waits for
 * poll_parked_count + blocking_parked_count >= mutator_count - 1;
 * release_safepoint drain-waits for poll_parked_count == 0 only.
 *
 * Synchronization:
 *   - safepoint_requested is atomic; mutators read with memory_order_acquire,
 *     the collector writes with memory_order_release.
 *   - All counters are guarded by sp_lock (lock cost already paid for condvar).
 *   - sp_cv is broadcast by both the collector and poll-parked mutators.
 */

atomic_int idris2_safepoint_requested = 0;

/* The collector may invoke Idris finalizers whose function-entry polls
 * must not park the very thread responsible for releasing this safepoint. */
static _Thread_local int sp_is_collector = 0;

static int mutator_count = 0;
static int poll_parked_count = 0;
static int blocking_parked_count = 0;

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
    pthread_mutex_lock(&sp_lock);
    /* A collector may already have counted all existing mutators and
     * entered the heap. A new thread must not join mid-collection. Its
     * transferred closure reference keeps the pending work externally live
     * until registration completes. */
    while (atomic_load_explicit(&idris2_safepoint_requested,
                                memory_order_acquire) != 0)
      pthread_cond_wait(&sp_cv, &sp_lock);
    pthread_setspecific(sp_registered_key, (void *)1);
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
  if (sp_is_collector)
    return;
  sp_ensure_registered();
  pthread_mutex_lock(&sp_lock);
  /* Re-check under the lock — the request may have been released
   * between the poll's atomic_load and our lock acquire. */
  if (atomic_load_explicit(&idris2_safepoint_requested,
                           memory_order_acquire) != 0) {
    poll_parked_count++;
    pthread_cond_broadcast(&sp_cv);
    while (atomic_load_explicit(&idris2_safepoint_requested,
                                memory_order_acquire) != 0) {
      pthread_cond_wait(&sp_cv, &sp_lock);
    }
    poll_parked_count--;
    /* Drain-wake: release_safepoint waits for poll_parked_count==0. */
    if (poll_parked_count == 0)
      pthread_cond_broadcast(&sp_cv);
  }
  pthread_mutex_unlock(&sp_lock);
}

/* Treat blocking primitives as parked: bump blocking_parked_count so the
 * collector can account for this thread without expecting it to respond to
 * broadcasts.  On resume, wait for any active safepoint to clear before
 * decrementing — ensures the thread does not re-enter the heap mid-collection.
 */
void idris2_safepoint_park_for_blocking(void) {
  sp_ensure_registered();
  pthread_mutex_lock(&sp_lock);
  blocking_parked_count++;
  pthread_cond_broadcast(&sp_cv);
  pthread_mutex_unlock(&sp_lock);
}

void idris2_safepoint_unpark_after_blocking(void) {
  pthread_mutex_lock(&sp_lock);
  /* Wait for any active safepoint to clear before returning to mutator code.
   * Do NOT wait inside a cond_wait that increments poll_parked_count — we
   * are already counted in blocking_parked_count, so adding ourselves to
   * poll_parked_count would double-count and confuse the drain-wait. */
  while (atomic_load_explicit(&idris2_safepoint_requested,
                              memory_order_acquire) != 0) {
    pthread_cond_wait(&sp_cv, &sp_lock);
  }
  if (blocking_parked_count > 0)
    blocking_parked_count--;
  pthread_mutex_unlock(&sp_lock);
}

/* Collector entry point.  Sets the request flag and waits for every
 * other registered mutator to be parked (either via poll or blocking).
 * The collector itself counts as a mutator so the target is
 * poll_parked_count + blocking_parked_count >= mutator_count - 1. */
void idris2_request_safepoint(void) {
  sp_ensure_registered();
  sp_is_collector = 1;
  pthread_mutex_lock(&sp_lock);
  atomic_store_explicit(&idris2_safepoint_requested, 1, memory_order_release);
  pthread_cond_broadcast(&sp_cv);
  while (poll_parked_count + blocking_parked_count < mutator_count - 1) {
    pthread_cond_wait(&sp_cv, &sp_lock);
  }
  pthread_mutex_unlock(&sp_lock);
}

void idris2_release_safepoint(void) {
  sp_is_collector = 0;
  pthread_mutex_lock(&sp_lock);
  atomic_store_explicit(&idris2_safepoint_requested, 0, memory_order_release);
  pthread_cond_broadcast(&sp_cv);
  /* Drain poll_parked_count only.  Blocking-parked threads are in syscalls
   * and cannot respond to broadcasts; waiting for them here would deadlock.
   * They will decrement blocking_parked_count when their syscall returns and
   * they call unpark_after_blocking.  The drain-wait for poll_parked_count
   * prevents starvation: without it a tight request/release loop can leave
   * a poll-parked worker permanently stuck in its cond_wait. */
  while (poll_parked_count > 0) {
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
  int v = poll_parked_count + blocking_parked_count;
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
