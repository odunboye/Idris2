#include "memoryManagement.h"
#include "refc_util.h"
#include "runtime.h"

#include <pthread.h>
#include <stdio.h>

/* Many captures make it easy for both workers to take the shared-copy path
 * before either has consumed its original closure reference. */
enum { CAPTURES = 240, ROUNDS = 1024 };

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
static Value *source;
static unsigned generation;
static unsigned complete;
static int stopping;

static void *consume(void *arg) {
  (void)arg;
  idris2_safepoint_register_mutator();
  unsigned seen = 0;
  for (;;) {
    pthread_mutex_lock(&lock);
    while (!stopping && generation == seen)
      pthread_cond_wait(&ready, &lock);
    if (stopping) {
      pthread_mutex_unlock(&lock);
      break;
    }
    Value *closure = source;
    seen = generation;
    pthread_mutex_unlock(&lock);

    Value *partially_applied = idris2_tailcall_apply_closure(closure, NULL);
    idris2_removeReference(partially_applied);

    pthread_mutex_lock(&lock);
    complete++;
    pthread_cond_broadcast(&ready);
    pthread_mutex_unlock(&lock);
  }
  idris2_safepoint_unregister_mutator();
  return NULL;
}

static Value *consume_pair(Value *first, Value *second) {
  idris2_removeReference(first);
  return second;
}

static void check_saturated_application(Value *sentinel) {
  Value_Closure *closure = idris2_mkClosure((ClosureFun)consume_pair, 2, 1);
  closure->args[0] = idris2_newReference(sentinel);

  Value *shared = idris2_newReference((Value *)closure);
  Value *result = idris2_apply_closure(shared, idris2_newReference(sentinel));
  IDRIS2_REFC_VERIFY(result == sentinel, "shared application returned the wrong value");
  idris2_removeReference(result);
  IDRIS2_REFC_VERIFY(atomic_load(&sentinel->header.refCounter) == 2,
                     "shared application changed the original captures");

  result = idris2_apply_closure((Value *)closure, idris2_newReference(sentinel));
  IDRIS2_REFC_VERIFY(result == sentinel, "unique application returned the wrong value");
  idris2_removeReference(result);
  IDRIS2_REFC_VERIFY(atomic_load(&sentinel->header.refCounter) == 1,
                     "unique application leaked a capture");
}

int main(void) {
  idris2_safepoint_register_mutator();
  Value *sentinel = (Value *)idris2_mkString("capture");
  check_saturated_application(sentinel);
  pthread_t first, second;
  IDRIS2_REFC_VERIFY(pthread_create(&first, NULL, consume, NULL) == 0,
                     "could not start first closure worker");
  IDRIS2_REFC_VERIFY(pthread_create(&second, NULL, consume, NULL) == 0,
                     "could not start second closure worker");

  unsigned remaining = 1;
  for (int round = 0; round < ROUNDS; round++) {
    Value_Closure *closure = idris2_mkClosure(NULL, CAPTURES + 2, CAPTURES);
    for (int i = 0; i < CAPTURES; i++)
      closure->args[i] = idris2_newReference(sentinel);

    pthread_mutex_lock(&lock);
    source = idris2_newReference((Value *)closure);
    complete = 0;
    generation++;
    pthread_cond_broadcast(&ready);
    while (complete < 2)
      pthread_cond_wait(&ready, &lock);
    pthread_mutex_unlock(&lock);

    remaining = atomic_load_explicit(&sentinel->header.refCounter,
                                     memory_order_acquire);
    if (remaining != 1)
      break;
  }

  pthread_mutex_lock(&lock);
  stopping = 1;
  pthread_cond_broadcast(&ready);
  pthread_mutex_unlock(&lock);
  pthread_join(first, NULL);
  pthread_join(second, NULL);

  idris2_removeReference(sentinel);
  idris2_safepoint_unregister_mutator();
  if (remaining != 1) {
    fprintf(stderr, "capture references after shared application: %u\n", remaining);
    return 1;
  }

  puts("shared closure captures released: OK");
  return 0;
}
