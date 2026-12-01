#include "runtime.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>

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
  idris2_safepoint_unregister_mutator();
  puts("Bits64 ownership and representation: OK");
  return 0;
}
