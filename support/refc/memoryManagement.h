#pragma once

#include "cBackend.h"

Value *idris2_newValue(size_t size);
Value *idris2_newReference(Value *source);
void idris2_removeReference(Value *source);

#define IDRIS2_NEW_VALUE(t) ((t *)idris2_newValue(sizeof(t)))

Value_Constructor *idris2_newConstructor(int total, int tag);

/* Only fully initialized immutable constructor graphs can be certified.
 * Mutable references, closures and managed pointers are conservatively
 * unknown even when their current contents happen to be acyclic. */
static inline int idris2_isAcyclicValue(Value *v) {
  if (!v || idris2_vp_is_unboxed(v))
    return 1;
  switch (v->header.tag) {
  case CONSTRUCTOR_TAG:
  case INLINE_BITS64_CONS_TAG:
    return atomic_load_explicit(&v->header.acyclic, memory_order_relaxed);
  case BITS32_TAG:
  case BITS64_TAG:
  case INT32_TAG:
  case INT64_TAG:
  case INTEGER_TAG:
  case DOUBLE_TAG:
  case STRING_TAG:
    return 1;
  default:
    return 0;
  }
}

static inline void idris2_sealConstructor(Value_Constructor *node) {
  int first = node->header.tag == INLINE_BITS64_CONS_TAG;
  for (int i = first; i < node->total; i++)
    if (!idris2_isAcyclicValue(node->args[i]))
      return;
  atomic_store_explicit(&node->header.acyclic, 1, memory_order_relaxed);
}

/* Canonical storage type for closure function pointers.
 * All closures use FUN0..FUN16 or FUNStar at call sites; this type is used
 * only for storing the pointer in Value_Closure and passing it around.
 * Guard matches _datatypes.h so the two headers can be included independently.
 */
#ifndef CLOSUREFUN_DEFINED
#define CLOSUREFUN_DEFINED
typedef Value *(*ClosureFun)(void);
#endif

Value_Closure *idris2_mkClosure(ClosureFun f, uint8_t arity, uint8_t filled);

Value *idris2_mkDouble(double d);
#define idris2_mkChar(x)                                                       \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))
#define idris2_mkBits8(x)                                                      \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))
#define idris2_mkBits16(x)                                                     \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))

#if !defined(UINTPTR_WIDTH)
#define idris2_mkBits32(x)                                                     \
  ((idris2_vp_int_shift == 16)                                                 \
       ? (idris2_mkBits32_Boxed(x))                                            \
       : ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1)))
#define idris2_mkInt32(x)                                                      \
  ((idris2_vp_int_shift == 16)                                                 \
       ? (idris2_mkInt32_Boxed(x))                                             \
       : ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1)))

#elif UINTPTR_WIDTH >= 64
#define idris2_mkBits32(x)                                                     \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))
#define idris2_mkInt32(x)                                                      \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))

#elif UINTPTR_WIDTH >= 32
#define idris2_mkBits32(x) (idris2_mkBits32_Boxed(x))
#define idris2_mkInt32(x) (idris2_mkInt32_Boxed(x))

#else
#error "unsupported uintptr_t width"
#endif

#define idris2_mkInt8(x)                                                       \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))
#define idris2_mkInt16(x)                                                      \
  ((Value *)(((uintptr_t)(x) << idris2_vp_int_shift) + 1))
#define idris2_mkBool(x) (idris2_mkInt8(x))

Value *idris2_mkBits32_Boxed(uint32_t i);
/* A distinct symbol catches an archive/header mismatch at ordinary Bits64
 * creation sites. Every object sharing RefC values must use the same ABI. */
#if IDRIS2_REFC_HAS_PACKED_BITS64
#define idris2_mkBits64 idris2_mkBits64_packed_abi_v2
#endif
Value *idris2_mkBits64(uint64_t i);



Value *idris2_mkInt32_Boxed(int32_t i);
Value *idris2_mkInt64(int64_t i);

Value_Integer *idris2_mkInteger(void);
Value *idris2_mkIntegerLiteral(char *i);
#ifndef IDRIS2_NO_GMP
/* Fast-path allocator: stores v as an int64 with no mpz_init overhead. */
Value *idris2_mkIntegerFast(int64_t v);
#endif
Value_String *idris2_mkEmptyString(size_t l);
Value_String *idris2_mkString(char *);

Value_Pointer *idris2_makePointer(void *);
Value_GCPointer *idris2_makeGCPointer(void *ptr_Raw,
                                      Value_Closure *onCollectFct);
Value_Buffer *idris2_makeBuffer(void *buf);
Value_Array *idris2_makeArray(int length);

extern Value_Int64 const idris2_predefined_Int64[100];
extern Value_Bits64 const idris2_predefined_Bits64[100];
extern Value_Integer idris2_predefined_Integer[100];
Value *idris2_getPredefinedInteger(int n);
extern Value_String const idris2_predefined_nullstring;

// You need uncomment a debugging code in memoryManagement.c to use this.
void idris2_dumpMemoryStats(void);

// Run the Bacon-Rajan trial-deletion cycle collector.
// Called automatically when the candidate buffer fills; also called at the end
// of main() (injected by the code generator) to free any remaining cycles.
void idris2_collectCycles(void);

// Remove v from the cycle-collector's candidate buffer (cc_roots) if it is
// currently buffered.  Must be called before directly free()-ing a Value that
// bypasses idris2_removeReference (e.g. the fast-path in idris2_trampoline).
void idris2_cc_remove_if_buffered(Value *v);

/* Cycle-collector lock.  Mutators that perform a load-then-incref on an
 * _Atomic(Value*) slot (Value_IORef::v, Value_Array::arr[i]) must take
 * this lock around the brief window between atomic_load and
 * idris2_newReference, so that a concurrent writer's atomic_exchange +
 * removeReference cannot free the loaded pointer between the load and
 * the refcount bump.
 *
 * Recursive: safe to call from inside a holder of cc_mutex (e.g. from a
 * finalizer invoked via collectWhite).  No-op when IDRIS2_NO_THREADS. */
void idris2_cc_lock(void);
void idris2_cc_unlock(void);

/* Only the packed ABI can store a full Bits64 in a constructor pointer slot.
 * The immutable tag distinguishes a scalar slot from an owned Value edge. */
static inline int idris2_hasInlineListHead(const Value *node) {
#if IDRIS2_REFC_HAS_PACKED_BITS64
  return node->header.tag == INLINE_BITS64_CONS_TAG;
#else
  (void)node;
  return 0;
#endif
}

#if IDRIS2_REFC_HAS_PACKED_BITS64
/* Force a link-time mismatch when code can create an inline node but the
 * archive has only the older tag-only packed ABI. */
#define idris2_newBits64Cons idris2_newBits64Cons_packed_abi_v2
Value *idris2_newBits64Cons(Value *head, Value *tail, int tag);
#define idris2_newBits64ConsValue idris2_newBits64ConsValue_packed_abi_v2
Value *idris2_newBits64ConsValue(uint64_t head, Value *tail, int tag);
#else
static inline Value *idris2_newBits64Cons(Value *head, Value *tail, int tag) {
  Value_Constructor *node = idris2_newConstructor(2, tag);
  node->args[0] = head;
  node->args[1] = tail;
  return (Value *)node;
}
static inline Value *idris2_newBits64ConsValue(uint64_t head, Value *tail, int tag) {
  return idris2_newBits64Cons(idris2_mkBits64(head), tail, tag);
}

#endif

/* An inline head is newly owned. A conventional head is borrowed until
 * retained or transferred from a reused constructor shell. */
static inline Value *idris2_listHead(const Value *value, int used) {
  const Value_Constructor *node = (const Value_Constructor *)value;
#if IDRIS2_REFC_HAS_PACKED_BITS64
  if (idris2_hasInlineListHead(value)) {
    if (!used)
      return NULL;
    uint64_t payload;
    memcpy(&payload, &node->args[0], sizeof payload);
    return idris2_mkBits64(payload);
  }
#else
  (void)used;
#endif
  return node->args[0];
}

/* The caller proves the head is Bits64. This read never constructs a
 * temporary Value, including for full-width inline heads. */
static inline uint64_t idris2_listHeadBits64(const Value_Constructor *node) {
#if IDRIS2_REFC_HAS_PACKED_BITS64
  if (idris2_hasInlineListHead((const Value *)node)) {
    uint64_t payload;
    memcpy(&payload, &node->args[0], sizeof payload);
    return payload;
  }
#endif
  return idris2_vp_to_Bits64(node->args[0]);
}

/* Consume one list reference and return an owned tail. An exclusive node
 * transfers its edge; with a shared node the original edge stays intact. */
#if IDRIS2_REFC_HAS_PACKED_BITS64
#define idris2_consumeListTail idris2_consumeListTail_packed_abi_v2
Value *idris2_consumeListTail(Value_Constructor *node);
#else
static inline Value *idris2_consumeListTail(Value_Constructor *node) {
  Value *tail = node->args[1];
  if (atomic_load_explicit(&node->header.refCounter, memory_order_acquire) == 1)
    node->args[1] = NULL;
  else
    idris2_newReference(tail);
  idris2_removeReference((Value *)node);
  return tail;
}
#endif

static inline void idris2_retainListHead(const Value *node, Value *head) {
  if (!idris2_hasInlineListHead(node))
    idris2_newReference(head);
}
