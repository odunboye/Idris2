#include "runtime.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>

#ifndef IDRIS2_NO_THREADS
static void *drop_alias(void *node) {
  idris2_safepoint_register_mutator();
  idris2_removeReference(node);
  idris2_safepoint_unregister_mutator();
  return NULL;
}
#endif

static void check_acyclic_constructors(void) {
  Value *tail = idris2_newBits64ConsValue(UINT64_MAX, NULL, 1);
  idris2_sealConstructor((Value_Constructor *)tail);
  assert(idris2_isAcyclicValue(tail));
  Value *node = idris2_newBits64ConsValue(1, tail, 1);
  idris2_sealConstructor((Value_Constructor *)node);
  assert(idris2_isAcyclicValue(node));
  idris2_removeReference(node);

  Value_IORef *ref = IDRIS2_NEW_VALUE(Value_IORef);
  ref->header.tag = IOREF_TAG;
  Value_Constructor *container = idris2_newConstructor(1, 0);
  container->args[0] = (Value *)ref;
  idris2_sealConstructor(container);
  assert(!idris2_isAcyclicValue((Value *)container));
  atomic_init(&ref->v, idris2_newReference((Value *)container));
  idris2_removeReference((Value *)container);
  idris2_collectCycles();
}

static void check_consuming_tail(void) {
  Value *tail = idris2_newBits64ConsValue(UINT64_MAX, NULL, 1);
  Value *node = idris2_newBits64ConsValue(1, tail, 1);
  /* Force a buffered, exclusive node before transferring its tail. */
  idris2_removeReference(idris2_newReference(node));
  tail = idris2_consumeListTail((Value_Constructor *)node);
  assert(idris2_listHeadBits64((Value_Constructor *)tail) == UINT64_MAX);
  idris2_removeReference(tail);
  idris2_collectCycles();

#ifndef IDRIS2_NO_THREADS
  for (int i = 0; i < 64; ++i) {
    tail = idris2_newBits64ConsValue(UINT64_MAX, NULL, 1);
    node = idris2_newBits64ConsValue(1, tail, 1);
    pthread_t worker;
    Value *alias = idris2_newReference(node);
    assert(pthread_create(&worker, NULL, drop_alias, alias) == 0);
    Value *next = idris2_consumeListTail((Value_Constructor *)node);
    idris2_safepoint_park_for_blocking();
    assert(pthread_join(worker, NULL) == 0);
    idris2_safepoint_unpark_after_blocking();
    assert(idris2_listHeadBits64((Value_Constructor *)next) == UINT64_MAX);
    idris2_removeReference(next);
  }
#endif
}

int main(void) {
  const uint64_t values[] = {
      0, 99, 100, UINT64_C(4294967297),
      UINT64_MAX >> 2, (UINT64_MAX >> 2) + 1, UINT64_MAX};
  idris2_safepoint_register_mutator();
  for (size_t i = 0; i < sizeof values / sizeof values[0]; ++i) {
    uint64_t n = values[i];
    Value *first = idris2_mkBits64(n);
#if IDRIS2_REFC_HAS_PACKED_BITS64
    assert(!!idris2_vp_is_packed_bits64(first) == (n <= (UINT64_MAX >> 2)));
#else
    assert(!idris2_vp_is_unboxed(first));
#endif
    Value *shared = idris2_newReference(first);
    idris2_removeReference(first);
    assert(idris2_vp_to_Bits64(shared) == n);
    idris2_removeReference(shared);
  }
  Value *node = idris2_newBits64Cons(idris2_mkBits64(UINT64_MAX), NULL, 1);
  assert(!!idris2_hasInlineListHead(node) == IDRIS2_REFC_HAS_PACKED_BITS64);
  Value *head = idris2_listHead(node, 1);
  idris2_retainListHead(node, head);
  assert(idris2_vp_to_Bits64(head) == UINT64_MAX);
  idris2_removeReference(head);

  /* A C-created cycle deliberately exercises trial deletion. The collector
   * must walk the tail edge without interpreting the scalar as a pointer. */
  ((Value_Constructor *)node)->args[1] = idris2_newReference(node);
  idris2_removeReference(node);
  idris2_collectCycles();
  check_consuming_tail();
  check_acyclic_constructors();
  idris2_safepoint_unregister_mutator();
  puts("Bits64 ownership and representation: OK");
  return 0;
}
