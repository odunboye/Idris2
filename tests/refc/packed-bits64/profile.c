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

static void check_mixed_cycle(void) {
  enum { depth = 50000 };
  Value *payload = NULL;
  for (int i = 0; i < depth; ++i) {
    payload = idris2_newBits64ConsValue((uint64_t)i, payload, 1);
    idris2_sealConstructor((Value_Constructor *)payload);
  }
  assert(idris2_isAcyclicValue(payload));

  Value *back = idris2_Data_IORef_prim__newIORef(
      NULL, idris2_newReference(payload), NULL);
  assert(!idris2_isAcyclicValue(back));

  Value *chain = back;
  for (int i = 0; i < depth; ++i) {
    Value_Constructor *link = idris2_newConstructor(1, 0);
    link->args[0] = chain;
    idris2_sealConstructor(link);
    assert(!idris2_isAcyclicValue((Value *)link));
    chain = (Value *)link;
  }

  Value_Constructor *root = idris2_newConstructor(2, 0);
  root->args[0] = chain;
  root->args[1] = idris2_newReference(payload);
  idris2_sealConstructor(root);
  assert(!idris2_isAcyclicValue((Value *)root));
  /* The cell initially points at the certified list. Rewire it through
   * the runtime API after sealing the enclosing constructors. */
  assert(atomic_load_explicit(&payload->header.refCounter, memory_order_relaxed) == 3);
  idris2_Data_IORef_prim__writeIORef(
      NULL, back, idris2_newReference((Value *)root), NULL);
  Value *stored = idris2_Data_IORef_prim__readIORef(NULL, back, NULL);
  assert(stored == (Value *)root);
  idris2_removeReference(stored);
  assert(idris2_isAcyclicValue(payload));
  assert(atomic_load_explicit(&payload->header.refCounter, memory_order_relaxed) == 2);

  /* Trial deletion must restore both the live cycle and its shared branch. */
  idris2_removeReference(idris2_newReference((Value *)root));
  idris2_collectCycles();
  assert(atomic_load_explicit(&root->header.refCounter, memory_order_relaxed) == 2);
  assert(atomic_load_explicit(&payload->header.refCounter, memory_order_relaxed) == 2);

  /* The externally retained branch must survive, but lose the cycle's edge. */
  idris2_removeReference((Value *)root);
  idris2_collectCycles();
  assert(atomic_load_explicit(&payload->header.refCounter, memory_order_relaxed) == 1);
  assert(idris2_listHeadBits64((Value_Constructor *)payload) == depth - 1);
  idris2_removeReference(payload);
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

static Value *add_words(Value *initial, Value *item) {
  uint64_t sum = idris2_vp_to_Bits64(initial) + idris2_vp_to_Bits64(item);
  idris2_removeReference(initial);
  idris2_removeReference(item);
  return idris2_mkBits64(sum);
}

static Value *make_adder(Value *initial) {
  Value_Closure *adder = idris2_mkClosure((ClosureFun)add_words, 2, 1);
  adder->args[0] = initial;
  return (Value *)adder;
}

static void check_apply_two_arguments(void) {
  Value *callback = (Value *)idris2_mkClosure((ClosureFun)add_words, 2, 0);
  Value *result = idris2_apply_closure2(callback, idris2_mkBits64(UINT64_MAX),
                                      idris2_mkBits64(8));
  assert(idris2_vp_to_Bits64(result) == 7);
  idris2_removeReference(result);

  /* The first application must run before applying the returned closure. */
  callback = (Value *)idris2_mkClosure((ClosureFun)make_adder, 1, 0);
  result = idris2_apply_closure2(callback, idris2_mkBits64(UINT64_MAX),
                                idris2_mkBits64(8));
  assert(idris2_vp_to_Bits64(result) == 7);
  idris2_removeReference(result);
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
  check_mixed_cycle();
  check_apply_two_arguments();
  idris2_safepoint_unregister_mutator();
  puts("Bits64 ownership and representation: OK");
  return 0;
}
