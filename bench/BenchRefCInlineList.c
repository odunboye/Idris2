/*
 * Prototype of a monomorphic Bits64 list. Build against either RefC archive
 * with matching headers and flags. The "boundary" mode copies to an ordinary
 * RefC list before summing, as a polymorphic caller would require.
 */
#include "runtime.h"

#include <inttypes.h>

typedef struct InlineNode {
  _Atomic size_t refs;
  uint64_t value;
  struct InlineNode *tail;
} InlineNode;

static InlineNode *push(uint64_t value, InlineNode *tail) {
  InlineNode *head = malloc(sizeof *head);
  IDRIS2_REFC_VERIFY(head, "inline node allocation failed");
  atomic_init(&head->refs, 1);
  head->value = value;
  head->tail = tail;
  return head;
}

static InlineNode *retain(InlineNode *head) {
  if (head)
    atomic_fetch_add_explicit(&head->refs, 1, memory_order_relaxed);
  return head;
}

/* The only edge is to an existing node, so nodes form an acyclic list. */
static void release(InlineNode *head) {
  while (head && atomic_fetch_sub_explicit(&head->refs, 1,
                                           memory_order_acq_rel) == 1) {
    InlineNode *tail = head->tail;
    free(head);
    head = tail;
  }
}

static uint64_t sum_inline(const InlineNode *head) {
  uint64_t sum = 0;
  for (; head; head = head->tail) {
    idris2_safepoint_poll();
    sum += head->value;
  }
  return sum;
}

static Value *to_generic(const InlineNode *head) {
  Value *result = NULL;
  Value **next = &result;
  for (; head; head = head->tail) {
    idris2_safepoint_poll();
    Value_Constructor *cons = idris2_newConstructor(2, 1);
    cons->args[0] = idris2_mkBits64(head->value);
    cons->args[1] = NULL;
    *next = (Value *)cons;
    next = &cons->args[1];
  }
  return result;
}

static uint64_t sum_generic(const Value *head) {
  uint64_t sum = 0;
  while (head) {
    idris2_safepoint_poll();
    const Value_Constructor *cons = (const Value_Constructor *)head;
    sum += idris2_vp_to_Bits64(cons->args[0]);
    head = cons->args[1];
  }
  return sum;
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  idris2_safepoint_register_mutator();
  InlineNode *shared = push(UINT64_MAX, NULL);
  InlineNode *check = push(2, retain(shared));
  Value *boxed = to_generic(check);
  IDRIS2_REFC_VERIFY(sum_generic(boxed) == 1, "full-width boundary failed");
  idris2_removeReference(boxed);
  release(check);
  IDRIS2_REFC_VERIFY(sum_inline(shared) == UINT64_MAX, "shared tail was lost");
  release(shared);

  InlineNode *list = NULL;
  uint64_t remaining = strtoull(argv[2], NULL, 10);
  for (uint64_t value = 0; remaining != 0; --remaining) {
    idris2_safepoint_poll();
    list = push(++value, list);
  }
  uint64_t result;
  if (strcmp(argv[1], "inline") == 0) {
    result = sum_inline(list);
    release(list);
  } else if (strcmp(argv[1], "boundary") == 0) {
    boxed = to_generic(list);
    release(list);
    result = sum_generic(boxed);
    idris2_removeReference(boxed);
  } else {
    release(list);
    idris2_safepoint_unregister_mutator();
    return 2;
  }
  printf("%" PRIu64 "\n", result);
  idris2_safepoint_unregister_mutator();
  return 0;
}
