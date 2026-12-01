/* Expose the POSIX recursive-mutex API in strict C11 builds on glibc. */
#if defined(__linux__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdbool.h>

#include "_datatypes.h"
#include "refc_util.h"
#include "runtime.h"
#include "safepoint.h"

#if 0
struct {
  unsigned int n_newValue;
  unsigned int n_newReference;
  unsigned int n_actualNewReference;
  unsigned int n_immortalized;
  unsigned int n_removeReference;
  unsigned int n_tried_to_kill_immortals;
  unsigned int n_freed;
} idris2_memory_stat = {0, 0, 0, 0, 0, 00, 0};
#define IDRIS2_INC_MEMSTAT(x)                                                  \
  do {                                                                         \
    ++(idris2_memory_stat.x);                                                  \
  } while (0)

void idris2_dumpMemoryStats(void) {
  fprintf(
      stderr,
      "n_newValue = %u\n"
      "n_newReference = %u\n"
      "n_actualNewReference = %u\n"
      "n_immortalized = %u\n"
      "n_removeReference = %u\n"
      "n_tried_to_kill_immortals = %u\n"
      "n_freed = %u\n",
      idris2_memory_stat.n_newValue, idris2_memory_stat.n_newReference,
      idris2_memory_stat.n_actualNewReference,
      idris2_memory_stat.n_immortalized, idris2_memory_stat.n_removeReference,
      idris2_memory_stat.n_tried_to_kill_immortals, idris2_memory_stat.n_freed);
}

#else
#define IDRIS2_INC_MEMSTAT(x) ((void)0)
// don't inline this, Because IDRIS2_MEMSTAT works only at compiling support
// libraries to suppressing overhead.
void idris2_dumpMemoryStats(void) {}
#endif

Value *idris2_newValue(size_t size) {
  /* Try to get memory aligned to pointer-size. Prefer C11 aligned_alloc
     (not available on some platforms like older macOS), then posix_memalign,
     and finally fall back to malloc which typically returns pointer-aligned
     memory suitable for our needs. */
#if defined(__STDC_VERSION__) && (__STDC_VERSION__ >= 201112L) &&              \
    !defined(__APPLE__) && !defined(_WIN32)
  Value *retVal = (Value *)aligned_alloc(
      sizeof(void *),
      ((size + sizeof(void *) - 1) / sizeof(void *)) * sizeof(void *));
#elif ((defined(_POSIX_C_SOURCE) && (_POSIX_C_SOURCE >= 200112L)) ||           \
       (defined(_XOPEN_SOURCE) && (_XOPEN_SOURCE >= 600))) &&                  \
    !defined(_WIN32)
  Value *retVal = NULL;
  IDRIS2_REFC_VERIFY(
      posix_memalign((void **)&retVal, sizeof(void *),
                     ((size + sizeof(void *) - 1) / sizeof(void *)) *
                         sizeof(void *)) == 0,
      "posix_memalign failed");
#else
  Value *retVal = (Value *)IDRIS2_MALLOC(size);
#endif
  IDRIS2_REFC_VERIFY(retVal && !idris2_vp_is_unboxed(retVal), "malloc failed");
  IDRIS2_INC_MEMSTAT(n_newValue);
  retVal->header.refCounter = 1;
  retVal->header.tag = NO_TAG;
  retVal->header.reserved = 0; // colour=BLACK, buffered=false (clean state)
  return retVal;
}

Value_Constructor *idris2_newConstructor(int total, int tag) {
  Value_Constructor *retVal = (Value_Constructor *)idris2_newValue(
      sizeof(Value_Constructor) + sizeof(Value *) * total);
  retVal->header.tag = CONSTRUCTOR_TAG;
  retVal->total = total;
  retVal->tag = tag;
  retVal->name = NULL;
  return retVal;
}

#if IDRIS2_REFC_HAS_PACKED_BITS64
Value *idris2_newBits64Cons(Value *head, Value *tail, int tag) {
  uint64_t payload = idris2_vp_to_Bits64(head);
  idris2_removeReference(head);
  return idris2_newBits64ConsValue(payload, tail, tag);
}

Value *idris2_newBits64ConsValue(uint64_t payload, Value *tail, int tag) {
  Value_Constructor *node = idris2_newConstructor(2, tag);
  node->header.tag = INLINE_BITS64_CONS_TAG;
  memcpy(&node->args[0], &payload, sizeof payload);
  node->args[1] = tail;
  return (Value *)node;
}
#endif

Value_Closure *idris2_mkClosure(ClosureFun f, uint8_t arity, uint8_t filled) {
  Value_Closure *retVal = (Value_Closure *)idris2_newValue(
      sizeof(Value_Closure) + sizeof(Value *) * filled);
  retVal->header.tag = CLOSURE_TAG;
  retVal->f = f;
  retVal->arity = arity;
  retVal->filled = filled;
  return retVal; // caller must initialize args[].
}

Value *idris2_mkDouble(double d) {
  Value_Double *retVal = IDRIS2_NEW_VALUE(Value_Double);
  retVal->header.tag = DOUBLE_TAG;
  retVal->d = d;
  return (Value *)retVal;
}

Value *idris2_mkBits32_Boxed(uint32_t i) {
  Value_Bits32 *retVal = IDRIS2_NEW_VALUE(Value_Bits32);
  retVal->header.tag = BITS32_TAG;
  retVal->ui32 = i;
  return (Value *)retVal;
}

Value *idris2_mkBits64(uint64_t i) {
#if IDRIS2_REFC_HAS_PACKED_BITS64
  if (i <= (UINT64_MAX >> 2))
    return (Value *)(uintptr_t)((i << 2) | IDRIS2_REFC_BITS64_TAG);
#endif
  if (i < 100)
    return (Value *)&idris2_predefined_Bits64[i];

  Value_Bits64 *retVal = IDRIS2_NEW_VALUE(Value_Bits64);
  retVal->header.tag = BITS64_TAG;
  retVal->ui64 = i;
  return (Value *)retVal;
}

Value *idris2_mkInt32_Boxed(int32_t i) {
  Value_Int32 *retVal = IDRIS2_NEW_VALUE(Value_Int32);
  retVal->header.tag = INT32_TAG;
  retVal->i32 = i;
  return (Value *)retVal;
}

Value *idris2_mkInt64(int64_t i) {
  if (i >= 0 && i < 100)
    return (Value *)&idris2_predefined_Int64[i];

  Value_Int64 *retVal = IDRIS2_NEW_VALUE(Value_Int64);
  retVal->header.tag = INT64_TAG;
  retVal->i64 = i;
  return (Value *)retVal;
}

Value_Integer *idris2_mkInteger(void) {
  Value_Integer *retVal = IDRIS2_NEW_VALUE(Value_Integer);
  retVal->header.tag = INTEGER_TAG;
#ifndef IDRIS2_NO_GMP
  retVal->header.reserved = 0; /* GMP path */
  mpz_init(IDRIS2_INT_MPZ(retVal));
#else
  retVal->i = 0;
#endif
  return retVal;
}

Value *idris2_mkIntegerLiteral(char *i) {
  Value_Integer *retVal = idris2_mkInteger();
#ifndef IDRIS2_NO_GMP
  mpz_set_str(IDRIS2_INT_MPZ(retVal), i, 10);
#else
  retVal->i = (int64_t)strtoll(i, NULL, 10);
#endif
  return (Value *)retVal;
}

#ifndef IDRIS2_NO_GMP
/* Allocate a small Integer without mpz_init — no GMP limb allocation. */
Value *idris2_mkIntegerFast(int64_t v) {
  Value_Integer *retVal = IDRIS2_NEW_VALUE(Value_Integer);
  retVal->header.tag = INTEGER_TAG;
  retVal->header.reserved = IDRIS2_INT_SMALL_BIT; /* small/fast path */
  IDRIS2_INT_FAST(retVal) = v;
  return (Value *)retVal;
}
#endif

Value_String *idris2_mkEmptyString(size_t l) {
  if (l == 1)
    return (Value_String *)&idris2_predefined_nullstring;

  Value_String *retVal = IDRIS2_NEW_VALUE(Value_String);
  retVal->header.tag = STRING_TAG;
  retVal->str = (char *)IDRIS2_MALLOC(l);
  memset(retVal->str, 0, l);
  return retVal;
}

Value_String *idris2_mkString(char *s) {
  if (s[0] == '\0')
    return (Value_String *)&idris2_predefined_nullstring;

  Value_String *retVal = IDRIS2_NEW_VALUE(Value_String);
  int l = strlen(s);
  retVal->header.tag = STRING_TAG;
  retVal->str = (char *)IDRIS2_MALLOC(l + 1);
  memset(retVal->str, 0, l + 1);
  memcpy(retVal->str, s, l);
  return retVal;
}

Value_Pointer *idris2_makePointer(void *ptr_Raw) {
  Value_Pointer *p = IDRIS2_NEW_VALUE(Value_Pointer);
  p->header.tag = POINTER_TAG;
  p->p = ptr_Raw;
  return p;
}

Value_GCPointer *idris2_makeGCPointer(void *ptr_Raw,
                                      Value_Closure *onCollectFct) {
  Value_GCPointer *p = IDRIS2_NEW_VALUE(Value_GCPointer);
  p->header.tag = GC_POINTER_TAG;
  p->p = idris2_makePointer(ptr_Raw);
  p->onCollectFct = onCollectFct;
  return p;
}

Value_Buffer *idris2_makeBuffer(void *buf) {
  Value_Buffer *b = IDRIS2_NEW_VALUE(Value_Buffer);
  b->header.tag = BUFFER_TAG;
  b->buffer = buf;
  return b;
}

Value_Array *idris2_makeArray(int length) {
  Value_Array *a = IDRIS2_NEW_VALUE(Value_Array);
  a->header.tag = ARRAY_TAG;
  a->capacity = length;
  /* Slots are _Atomic(Value *).  On all platforms the RefC backend supports,
   * sizeof(_Atomic(Value*)) == sizeof(Value*) and the type is lock-free; we
   * assert the latter at startup elsewhere.  memset to 0 is a valid initial
   * value for atomic pointers (zero-initialization is well-defined). */
  a->arr = (_Atomic(Value *) *)IDRIS2_MALLOC(sizeof(_Atomic(Value *)) * length);
  memset(a->arr, 0, sizeof(_Atomic(Value *)) * length);
  return a;
}

Value *idris2_newReference(Value *source) {
  IDRIS2_INC_MEMSTAT(n_newReference);
  // note that we explicitly allow NULL as source (for erased arguments)
  if (source && !idris2_vp_is_unboxed(source) &&
      atomic_load_explicit(&source->header.refCounter, memory_order_relaxed) !=
          IDRIS2_VP_REFCOUNTER_MAX) {
    IDRIS2_INC_MEMSTAT(n_actualNewReference);
    uint32_t prev = atomic_fetch_add_explicit(&source->header.refCounter, 1,
                                              memory_order_relaxed);
    if (prev + 1 == IDRIS2_VP_REFCOUNTER_MAX)
      IDRIS2_INC_MEMSTAT(n_immortalized);
  }
  return source;
}

// ============================================================
// Bacon-Rajan trial-deletion cycle collector
// ============================================================
//
// The low bits of Value_header.reserved hold cycle-collector state; preserve
// the other bits (including the Integer representation flag in bit 7):
//   bits 0-1: colour  (BLACK=0, GREY=1, WHITE=2, PURPLE=3)
//   bit  2:   buffered (object is in cc_roots[])
//
// Colours follow the Bacon-Rajan (2001) paper:
//   BLACK  - in use / known live
//   GREY   - being traced during trial deletion
//   WHITE  - confirmed garbage (all refs internal to cycle)
//   PURPLE - potential cycle root (refcount fell but did not reach 0)

#define CC_BLACK 0u
#define CC_GREY 1u
#define CC_WHITE 2u
#define CC_PURPLE 3u

#define CC_COLOUR_MASK 0x03u
#define CC_BUFFERED_BIT 0x04u

#define CC_GET_COLOUR(v) ((v)->header.reserved & CC_COLOUR_MASK)
#define CC_SET_COLOUR(v, c)                                                    \
  ((v)->header.reserved =                                                      \
       (uint8_t)(((v)->header.reserved & ~CC_COLOUR_MASK) | (c)))
#define CC_GET_BUFFERED(v) ((v)->header.reserved & CC_BUFFERED_BIT)
#define CC_SET_BUFFERED(v) ((v)->header.reserved |= CC_BUFFERED_BIT)
#define CC_CLR_BUFFERED(v) ((v)->header.reserved &= (uint8_t)~CC_BUFFERED_BIT)

/* Immortal values (refCounter == IDRIS2_VP_REFCOUNTER_MAX == UINT32_MAX) may
 * reside in read-only memory (e.g. predefined constants in .rodata on
 * macOS/arm64).  Any attempt to atomically modify their refCounter causes
 * EXC_BAD_ACCESS / Bus error.  These helpers skip the modification for
 * immortal values. */
#define CC_CHILD_DEC(c)                                                        \
  do {                                                                         \
    if (atomic_load_explicit(&(c)->header.refCounter, memory_order_relaxed) != \
        IDRIS2_VP_REFCOUNTER_MAX)                                              \
      atomic_fetch_sub_explicit(&(c)->header.refCounter, 1,                    \
                                memory_order_relaxed);                         \
  } while (0)
#define CC_CHILD_INC(c)                                                        \
  do {                                                                         \
    if (atomic_load_explicit(&(c)->header.refCounter, memory_order_relaxed) != \
        IDRIS2_VP_REFCOUNTER_MAX)                                              \
      atomic_fetch_add_explicit(&(c)->header.refCounter, 1,                    \
                                memory_order_relaxed);                         \
  } while (0)

// Trigger a collection run when this many roots have accumulated.
#define CC_ROOTS_THRESHOLD 256

static Value **cc_roots = NULL;
/* cc_roots_len is written under CC_LOCK and read both under CC_LOCK and
 * outside CC_LOCK (for the cc_roots_len >= CC_ROOTS_THRESHOLD hint in
 * idris2_removeReference).  In threaded builds, declare it _Atomic so that
 * the out-of-lock reads are not data races (TSan fix).  The atomic ops under
 * CC_LOCK use memory_order_relaxed; the mutex provides the required fences.
 * The hint reads outside CC_LOCK also use relaxed — a slightly stale count
 * only means collection is triggered a step early or late, which is benign. */
#ifndef IDRIS2_NO_THREADS
static _Atomic size_t cc_roots_len = 0;
#define CC_ROOTS_LEN_HINT()                                                    \
  atomic_load_explicit(&cc_roots_len, memory_order_relaxed)
#else
static size_t cc_roots_len = 0;
#define CC_ROOTS_LEN_HINT() cc_roots_len
#endif
static size_t cc_roots_cap = 0;

/* Cycle-collector mutex.
 *
 * Guards cc_roots (the buffered-root list) and the BUFFERED/COLOUR header
 * bits that possibleCycleRoot / idris2_cc_remove_if_buffered /
 * idris2_collectCycles read and write.  Without this lock two threads
 * concurrently decrementing refcounts on potential cycle roots race on
 * cc_roots_push (realloc + length increment) and on the header bit flips,
 * producing duplicated buffer entries, lost entries, or torn headers.
 *
 * Recursive because collectWhite() invokes user finalizers via
 * idris2_apply_closure on GC_POINTER_TAG values, and those finalizers can
 * re-enter idris2_removeReference -> possibleCycleRoot on the same thread
 * while we still hold the lock.  pthread_once initializes the mutex lazily
 * so we don't need a constructor hook. */
#ifndef IDRIS2_NO_THREADS
static pthread_mutex_t cc_mutex;
static pthread_once_t cc_mutex_once = PTHREAD_ONCE_INIT;

/* Must be declared before CC_LOCK/CC_UNLOCK macros since the wrapper
 * functions (idris2_cc_lock/cc_unlock) expand those macros and need
 * this variable in scope. */
static _Thread_local int idris2_cc_lock_depth = 0;

static void cc_mutex_init(void) {
  pthread_mutexattr_t attr;
  pthread_mutexattr_init(&attr);
  pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_RECURSIVE);
  IDRIS2_REFC_VERIFY(pthread_mutex_init(&cc_mutex, &attr) == 0,
                     "cc_mutex init failed");
  pthread_mutexattr_destroy(&attr);
}

#define CC_LOCK()                                                              \
  do {                                                                         \
    pthread_once(&cc_mutex_once, cc_mutex_init);                               \
    pthread_mutex_lock(&cc_mutex);                                             \
    idris2_cc_lock_depth++;                                                    \
  } while (0)
#define CC_UNLOCK()                                                            \
  do {                                                                         \
    idris2_cc_lock_depth--;                                                    \
    pthread_mutex_unlock(&cc_mutex);                                           \
  } while (0)
#else
#define CC_LOCK() ((void)0)
#define CC_UNLOCK() ((void)0)
#endif

/* Exported wrappers for cross-translation-unit use (prim.c uses these to
 * serialize the brief load-then-incref window in prim__readIORef /
 * prim__arrayGet against the cycle collector).  Thin wrappers over
 * CC_LOCK / CC_UNLOCK. */
void idris2_cc_lock(void) { CC_LOCK(); }
void idris2_cc_unlock(void) { CC_UNLOCK(); }

/* Nesting depth of idris2_removeReference.  The cycle collector must only be
 * invoked at depth 1 (the outermost call), never from within a recursive free
 * traversal.  Triggering it mid-recursion lets markGrey trial-decrement
 * refcounts of objects that the ongoing recursion is still iterating over,
 * which corrupts the traversal and causes double-frees.
 *
 * This is per-thread state: the "outermost call" invariant is per-thread
 * (each worker has its own recursive free traversal).  A shared int would
 * let thread A suppress or trigger collection based on thread B's depth,
 * which is both racy and semantically wrong.  Use _Thread_local (C11) when
 * threading is enabled; fall back to plain static otherwise. */
#ifndef IDRIS2_NO_THREADS
static _Thread_local int idris2_removeRef_depth = 0;
/* Prevents re-entrant safepoint requests when a GC_POINTER finalizer runs
 * during collectWhite and triggers the threshold in removeReference. */
static _Thread_local int idris2_in_collect = 0;
/* idris2_cc_lock_depth is declared earlier (before CC_LOCK/CC_UNLOCK macros). */
/* Election flag: exactly one thread may drive request_safepoint at a time.
 * Without this, multiple threads simultaneously crossing CC_ROOTS_THRESHOLD
 * all call request_safepoint and park each other in a cycle — deadlock. */
static atomic_int cc_collect_in_progress = 0;
#else
static int idris2_removeRef_depth = 0;
static int idris2_in_collect = 0;
static int idris2_cc_lock_depth = 0;
#endif

static void cc_roots_push(Value *v) {
  if (cc_roots_len == cc_roots_cap) {
    cc_roots_cap = cc_roots_cap ? cc_roots_cap * 2 : 64;
    cc_roots =
        (Value **)IDRIS2_REALLOC(cc_roots, cc_roots_cap * sizeof(Value *));
    IDRIS2_REFC_VERIFY(cc_roots != NULL, "cc_roots realloc failed");
  }
  cc_roots[cc_roots_len++] = v;
}

// Only objects whose tag kind can contain Value* children can form cycles.
static bool cc_can_be_root(Value *v) {
  switch (v->header.tag) {
  case CLOSURE_TAG:
  case INLINE_BITS64_CONS_TAG:
  case CONSTRUCTOR_TAG:
  case IOREF_TAG:
  case ARRAY_TAG:
  case GC_POINTER_TAG:
    return true;
  default:
    return false;
  }
}

// The caller holds CC_LOCK across the decrement and this root update.
static void possibleCycleRootLocked(Value *v) {
  if (!cc_can_be_root(v))
    return;
  if (atomic_load_explicit(&v->header.refCounter, memory_order_relaxed) ==
      IDRIS2_VP_REFCOUNTER_MAX)
    return;
  if (CC_GET_COLOUR(v) != CC_PURPLE) {
    CC_SET_COLOUR(v, CC_PURPLE);
    if (!CC_GET_BUFFERED(v)) {
      CC_SET_BUFFERED(v);
      cc_roots_push(v);
    }
  }
}

// ---- Phase 1: MarkGrey -------------------------------------------------
// Simulate trial deletion of all internal (intra-cycle) references by
// decrementing child refcounts and marking every reachable node grey.

static void markGrey(Value *v) {
  if (!v || idris2_vp_is_unboxed(v))
    return;
  if (atomic_load_explicit(&v->header.refCounter, memory_order_relaxed) ==
      IDRIS2_VP_REFCOUNTER_MAX)
    return;
  if (CC_GET_COLOUR(v) == CC_GREY)
    return;
  CC_SET_COLOUR(v, CC_GREY);
  switch (v->header.tag) {
  case CLOSURE_TAG: {
    Value_Closure *cl = (Value_Closure *)v;
    for (int i = 0; i < cl->filled; i++) {
      Value *c = cl->args[i];
      if (!c || idris2_vp_is_unboxed(c))
        continue;
      CC_CHILD_DEC(c);
      markGrey(c);
    }
    break;
  }
  case INLINE_BITS64_CONS_TAG:
  case CONSTRUCTOR_TAG: {
    Value_Constructor *co = (Value_Constructor *)v;
    for (int i = idris2_hasInlineListHead(v); i < co->total; i++) {
      Value *c = co->args[i];
      if (!c || idris2_vp_is_unboxed(c))
        continue;
      CC_CHILD_DEC(c);
      markGrey(c);
    }
    break;
  }
  case IOREF_TAG: {
    Value *c = atomic_load_explicit(&((Value_IORef *)v)->v, memory_order_relaxed);
    if (c && !idris2_vp_is_unboxed(c)) {
      CC_CHILD_DEC(c);
      markGrey(c);
    }
    break;
  }
  case ARRAY_TAG: {
    Value_Array *a = (Value_Array *)v;
    for (int i = 0; i < a->capacity; i++) {
      Value *c = atomic_load_explicit(&a->arr[i], memory_order_relaxed);
      if (!c || idris2_vp_is_unboxed(c))
        continue;
      CC_CHILD_DEC(c);
      markGrey(c);
    }
    break;
  }
  case GC_POINTER_TAG: {
    Value_GCPointer *gcp = (Value_GCPointer *)v;
    if (gcp->p) {
      CC_CHILD_DEC((Value *)gcp->p);
      markGrey((Value *)gcp->p);
    }
    if (gcp->onCollectFct) {
      CC_CHILD_DEC((Value *)gcp->onCollectFct);
      markGrey((Value *)gcp->onCollectFct);
    }
    break;
  }
  default:
    break;
  }
}

// ---- Phase 2a: ScanBlack -----------------------------------------------
// Restore refcounts for objects that are still externally referenced.

static void scanBlack(Value *v) {
  if (!v || idris2_vp_is_unboxed(v))
    return;
  if (atomic_load_explicit(&v->header.refCounter, memory_order_relaxed) ==
      IDRIS2_VP_REFCOUNTER_MAX)
    return;
  CC_SET_COLOUR(v, CC_BLACK);
  switch (v->header.tag) {
  case CLOSURE_TAG: {
    Value_Closure *cl = (Value_Closure *)v;
    for (int i = 0; i < cl->filled; i++) {
      Value *c = cl->args[i];
      if (!c || idris2_vp_is_unboxed(c))
        continue;
      CC_CHILD_INC(c);
      if (CC_GET_COLOUR(c) != CC_BLACK)
        scanBlack(c);
    }
    break;
  }
  case INLINE_BITS64_CONS_TAG:
  case CONSTRUCTOR_TAG: {
    Value_Constructor *co = (Value_Constructor *)v;
    for (int i = idris2_hasInlineListHead(v); i < co->total; i++) {
      Value *c = co->args[i];
      if (!c || idris2_vp_is_unboxed(c))
        continue;
      CC_CHILD_INC(c);
      if (CC_GET_COLOUR(c) != CC_BLACK)
        scanBlack(c);
    }
    break;
  }
  case IOREF_TAG: {
    Value *c = atomic_load_explicit(&((Value_IORef *)v)->v, memory_order_relaxed);
    if (c && !idris2_vp_is_unboxed(c)) {
      CC_CHILD_INC(c);
      if (CC_GET_COLOUR(c) != CC_BLACK)
        scanBlack(c);
    }
    break;
  }
  case ARRAY_TAG: {
    Value_Array *a = (Value_Array *)v;
    for (int i = 0; i < a->capacity; i++) {
      Value *c = atomic_load_explicit(&a->arr[i], memory_order_relaxed);
      if (!c || idris2_vp_is_unboxed(c))
        continue;
      CC_CHILD_INC(c);
      if (CC_GET_COLOUR(c) != CC_BLACK)
        scanBlack(c);
    }
    break;
  }
  case GC_POINTER_TAG: {
    Value_GCPointer *gcp = (Value_GCPointer *)v;
    if (gcp->p) {
      CC_CHILD_INC((Value *)gcp->p);
      if (CC_GET_COLOUR((Value *)gcp->p) != CC_BLACK)
        scanBlack((Value *)gcp->p);
    }
    if (gcp->onCollectFct) {
      CC_CHILD_INC((Value *)gcp->onCollectFct);
      if (CC_GET_COLOUR((Value *)gcp->onCollectFct) != CC_BLACK)
        scanBlack((Value *)gcp->onCollectFct);
    }
    break;
  }
  default:
    break;
  }
}

// ---- Phase 2: Scan -----------------------------------------------------
// Mark WHITE nodes whose refcount stayed at 0 (garbage); restore live ones.

static void scan(Value *v) {
  if (!v || idris2_vp_is_unboxed(v))
    return;
  if (CC_GET_COLOUR(v) != CC_GREY)
    return;
  if (atomic_load_explicit(&v->header.refCounter, memory_order_relaxed) > 0) {
    scanBlack(v);
  } else {
    CC_SET_COLOUR(v, CC_WHITE);
    switch (v->header.tag) {
    case CLOSURE_TAG: {
      Value_Closure *cl = (Value_Closure *)v;
      for (int i = 0; i < cl->filled; i++)
        scan(cl->args[i]);
      break;
    }
    case INLINE_BITS64_CONS_TAG:
    case CONSTRUCTOR_TAG: {
      Value_Constructor *co = (Value_Constructor *)v;
      for (int i = idris2_hasInlineListHead(v); i < co->total; i++)
        scan(co->args[i]);
      break;
    }
    case IOREF_TAG:
      scan(atomic_load_explicit(&((Value_IORef *)v)->v, memory_order_relaxed));
      break;
    case ARRAY_TAG: {
      Value_Array *a = (Value_Array *)v;
      for (int i = 0; i < a->capacity; i++)
        scan(atomic_load_explicit(&a->arr[i], memory_order_relaxed));
      break;
    }
    case GC_POINTER_TAG: {
      Value_GCPointer *gcp = (Value_GCPointer *)v;
      scan((Value *)gcp->p);
      scan((Value *)gcp->onCollectFct);
      break;
    }
    default:
      break;
    }
  }
}

// ---- Phase 3: CollectWhite ---------------------------------------------

// Free non-Value internal resources of v, then free(v) itself.
// Child Values are reclaimed separately after the discovery traversal.
static void freeValueDirect(Value *v) {
  switch (v->header.tag) {
  case INTEGER_TAG:
#ifndef IDRIS2_NO_GMP
    if (!IDRIS2_INT_IS_SMALL((Value_Integer *)v))
      mpz_clear(IDRIS2_INT_MPZ((Value_Integer *)v));
#endif
    break;
  case STRING_TAG:
    IDRIS2_FREE(((Value_String *)v)->str);
    break;
  case BUFFER_TAG:
    IDRIS2_FREE(((Value_Buffer *)v)->buffer);
    break;
  case ARRAY_TAG:
    // arr entries were freed by the collectWhite recursion; free the array
    // itself.
    IDRIS2_FREE(((Value_Array *)v)->arr);
    break;
#ifndef IDRIS2_NO_THREADS
  case MUTEX_TAG: {
    Value_Mutex *m = (Value_Mutex *)v;
    pthread_mutex_destroy(m->mutex);
    IDRIS2_FREE(m->mutex);
    break;
  }
  case CONDITION_TAG: {
    Value_Condition *c = (Value_Condition *)v;
    pthread_cond_destroy(c->cond);
    IDRIS2_FREE(c->cond);
    break;
  }
  case SEMAPHORE_TAG: {
    Value_Semaphore *s = (Value_Semaphore *)v;
    pthread_cond_destroy(&s->cond);
    pthread_mutex_destroy(&s->mutex);
    break;
  }
  case BARRIER_TAG: {
    Value_Barrier *b = (Value_Barrier *)v;
    pthread_cond_destroy(&b->cond);
    pthread_mutex_destroy(&b->mutex);
    break;
  }
#endif /* IDRIS2_NO_THREADS */
  default:
    break;
  }
  IDRIS2_FREE(v);
}

typedef struct {
  Value **items;
  size_t len;
  size_t cap;
} WhiteList;

/* Discover first, reclaim later. A shared child or a back-edge can revisit a
 * node after its first DFS visit; freeing during DFS dereferenced freed headers. */
static void collectWhite(Value *v, WhiteList *white) {
  if (!v || idris2_vp_is_unboxed(v))
    return;
  if (CC_GET_COLOUR(v) != CC_WHITE || CC_GET_BUFFERED(v))
    return;
  CC_SET_COLOUR(v, CC_BLACK); // prevent re-entry

  if (white->len == white->cap) {
    white->cap = white->cap ? white->cap * 2 : 64;
    white->items = IDRIS2_REALLOC(white->items, white->cap * sizeof(Value *));
    IDRIS2_REFC_VERIFY(white->items, "white-list realloc failed");
  }
  white->items[white->len++] = v;

  switch (v->header.tag) {
  case CLOSURE_TAG: {
    Value_Closure *cl = (Value_Closure *)v;
    for (int i = 0; i < cl->filled; i++)
      collectWhite(cl->args[i], white);
    break;
  }
  case INLINE_BITS64_CONS_TAG:
  case CONSTRUCTOR_TAG: {
    Value_Constructor *co = (Value_Constructor *)v;
    for (int i = idris2_hasInlineListHead(v); i < co->total; i++)
      collectWhite(co->args[i], white);
    break;
  }
  case IOREF_TAG:
    collectWhite(atomic_load_explicit(&((Value_IORef *)v)->v, memory_order_relaxed), white);
    break;
  case ARRAY_TAG: {
    Value_Array *a = (Value_Array *)v;
    for (int i = 0; i < a->capacity; i++)
      collectWhite(atomic_load_explicit(&a->arr[i], memory_order_relaxed), white);
    break;
  }
  case GC_POINTER_TAG: {
    Value_GCPointer *gcp = (Value_GCPointer *)v;
    collectWhite((Value *)gcp->p, white);
    collectWhite((Value *)gcp->onCollectFct, white);
    break;
  }
  default:
    break;
  }

}

// ---- cc_roots bookkeeping helpers -------------------------------------

/* The caller holds CC_LOCK. Keep the buffer flag and entry in sync. */
static void removeBufferedRootLocked(Value *v) {
  if (!CC_GET_BUFFERED(v))
    return;
  for (size_t i = 0; i < cc_roots_len; i++) {
    if (cc_roots[i] == v) {
      cc_roots[i] = cc_roots[cc_roots_len - 1];
      cc_roots_len--;
      break;
    }
  }
  CC_CLR_BUFFERED(v);
}

/* Used by runtime paths that free a value outside idris2_removeReference. */
void idris2_cc_remove_if_buffered(Value *v) {
  if (!v || idris2_vp_is_unboxed(v))
    return;
  CC_LOCK();
  removeBufferedRootLocked(v);
  CC_UNLOCK();
}

#if IDRIS2_REFC_HAS_PACKED_BITS64
Value *idris2_consumeListTail(Value_Constructor *node) {
  Value *value = (Value *)node;
  Value *tail = node->args[1];
  if (idris2_hasInlineListHead(value)) {
    /* A writer can still be buffering a node after decrementing 2 to 1.
     * Claim the exclusive node and remove any buffered root under its lock. */
    CC_LOCK();
    if (atomic_load_explicit(&node->header.refCounter, memory_order_acquire) == 1) {
      removeBufferedRootLocked(value);
      CC_UNLOCK();
      IDRIS2_INC_MEMSTAT(n_removeReference);
      IDRIS2_INC_MEMSTAT(n_freed);
      IDRIS2_FREE(node);
      if (CC_ROOTS_LEN_HINT() >= CC_ROOTS_THRESHOLD &&
          idris2_removeRef_depth == 0 && idris2_cc_lock_depth == 0)
        idris2_collectCycles();
      return tail;
    }
    CC_UNLOCK();
  }

  if (atomic_load_explicit(&node->header.refCounter, memory_order_acquire) == 1)
    node->args[1] = NULL;
  else
    idris2_newReference(tail);
  idris2_removeReference(value);
  return tail;
}
#endif

// ---- Main entry point --------------------------------------------------

void idris2_collectCycles(void) {
  if (idris2_in_collect)
    return;
#ifndef IDRIS2_NO_THREADS
  int expected = 0;
  if (!atomic_compare_exchange_strong_explicit(&cc_collect_in_progress,
                                               &expected, 1,
                                               memory_order_acq_rel,
                                               memory_order_relaxed)) {
    /* Another thread won the election.  Return without polling — the caller
     * is inside removeReference and may hold uncounted raw Value* pointers
     * on the C stack.  The elected collector will wait for all mutators to
     * reach their next function-entry safepoint poll (Phase 4 codegen). */
    return;
  }
#endif
  idris2_request_safepoint();
  idris2_in_collect = 1;
  if (cc_roots_len == 0) {
    idris2_in_collect = 0;
    idris2_release_safepoint();
#ifndef IDRIS2_NO_THREADS
    atomic_store_explicit(&cc_collect_in_progress, 0, memory_order_release);
#endif
    return;
  }

  bool finalized;
  do {
  finalized = false;
  // Phase 1 (MarkRoots + MarkGrey):
  //   - PURPLE roots: begin trial deletion via markGrey.
  //   - GREY roots: already visited by markGrey() as a child of another root
  //     in this same pass.  Leave them in cc_roots so Phase 2 (scan) can
  //     inspect their trial-decremented refcount and either restore them via
  //     scanBlack or mark them WHITE for collection.  Do NOT free them here —
  //     their rc was decremented by the parent's markGrey traversal and may
  //     still be restored to > 0 by a subsequent scanBlack call.
  //   - All other colours (BLACK/WHITE): stale entry — the object was already
  //     removed from cc_roots and freed by removeReference when its rc reached
  //     0.  This branch should be unreachable now, but guard it defensively.
  for (size_t i = 0; i < cc_roots_len; i++) {
    Value *v = cc_roots[i];
    if (CC_GET_COLOUR(v) == CC_PURPLE) {
      markGrey(v);
    }
    // GREY: leave in cc_roots for Phase 2 scan() to handle.
    // (BLACK/WHITE entries are removed by removeReference before they get
    // here.)
  }

  // Phase 2 (Scan): restore live objects, mark confirmed garbage WHITE.
  for (size_t i = 0; i < cc_roots_len; i++) {
    if (cc_roots[i])
      scan(cc_roots[i]);
  }

  // Phase 3 (CollectRoots/CollectWhite): free garbage cycles.
  // Swap out the roots array first so that possibleCycleRoot calls from
  // finalizers (during CollectWhite) go to a fresh list.
  size_t old_len = cc_roots_len;
  Value **old_roots = cc_roots;
  cc_roots = NULL;
  cc_roots_len = 0;
  cc_roots_cap = 0;

  WhiteList white = {0};
  for (size_t i = 0; i < old_len; i++)
    CC_CLR_BUFFERED(old_roots[i]);
  for (size_t i = 0; i < old_len; i++)
    collectWhite(old_roots[i], &white);
  IDRIS2_FREE(old_roots);

  bool has_finalizers = false;
  for (size_t i = 0; i < white.len; i++) {
    Value *v = white.items[i];
    if (v->header.tag == GC_POINTER_TAG &&
        ((Value_GCPointer *)v)->onCollectFct != NULL)
      has_finalizers = true;
  }

  if (has_finalizers) {
    /* Callbacks execute normal Idris code, not trial-deleted (rc==0) objects.
     * Discovery marked every candidate BLACK. scanBlack therefore restores
     * each node's outgoing edges exactly once without recursive revisits.
     * Pin EVERY candidate so callback releases cannot invalidate this list.
     * This also allows a callback to resurrect an object in a live IORef. */
    for (size_t i = 0; i < white.len; i++)
      scanBlack(white.items[i]);
    for (size_t i = 0; i < white.len; i++)
      idris2_newReference(white.items[i]);
    /* User finalizers may block, fork or join. Once normal counts are
     * restored and candidates pinned, resume mutators while callbacks run.
     * The collector election remains held, preventing another trial pass. */
    idris2_release_safepoint();
    for (size_t i = 0; i < white.len; i++) {
      Value *v = white.items[i];
      if (v->header.tag == GC_POINTER_TAG) {
        Value_GCPointer *gcp = (Value_GCPointer *)v;
        Value *finalizer = (Value *)gcp->onCollectFct;
        if (finalizer) {
          /* Detach before invocation: resurrection or re-entry must not
           * run this finalizer a second time. Transfer the closure, but
           * borrow the still-owned pointer wrapper for the callback. */
          gcp->onCollectFct = NULL;
          Value *c1 = idris2_apply_closure(
              finalizer, idris2_newReference((Value *)gcp->p));
          Value *result = idris2_apply_closure(c1, NULL);
          idris2_removeReference(result);
          finalized = true;
        }
      }
    }
    for (size_t i = 0; i < white.len; i++)
      idris2_removeReference(white.items[i]);
    idris2_request_safepoint();
    /* Unpinning buffers remaining cycles. Re-scan them with their actual
     * post-callback references; never blindly free a resurrected graph. */
  } else {
    for (size_t i = 0; i < white.len; i++)
      freeValueDirect(white.items[i]);
  }
  IDRIS2_FREE(white.items);
  } while (finalized && cc_roots_len != 0);
  idris2_in_collect = 0;
  idris2_release_safepoint();
#ifndef IDRIS2_NO_THREADS
  atomic_store_explicit(&cc_collect_in_progress, 0, memory_order_release);
#endif
}

/* Release a constructor whose last reference has been dropped and whose
 * cycle-root entry has already been removed. The caller holds the release
 * depth marker for this entire chain. */
static void releaseConstructorTail(Value_Constructor *constr) {
  for (;;) {
    int last = constr->total - 1;
    for (int i = idris2_hasInlineListHead((Value *)constr); i < last; i++)
      idris2_removeReference(constr->args[i]);
    if (last < 0) {
      IDRIS2_FREE(constr);
      return;
    }

    Value *tail = constr->args[last];
    if (!tail || idris2_vp_is_unboxed(tail) ||
        (tail->header.tag != CONSTRUCTOR_TAG &&
         tail->header.tag != INLINE_BITS64_CONS_TAG)) {
      idris2_removeReference(tail);
      IDRIS2_FREE(constr);
      return;
    }

    /* The transferred edge keeps the child alive until its decrement.
     * The zero-count parent is unbuffered and cannot be reached by live code. */
    IDRIS2_FREE(constr);
    IDRIS2_INC_MEMSTAT(n_removeReference);
    if (atomic_load_explicit(&tail->header.refCounter, memory_order_relaxed) ==
        IDRIS2_VP_REFCOUNTER_MAX) {
      IDRIS2_INC_MEMSTAT(n_tried_to_kill_immortals);
      return;
    }

    CC_LOCK();
    uint32_t old_rc = atomic_fetch_sub_explicit(&tail->header.refCounter, 1,
                                                memory_order_acq_rel);
    if (old_rc != 1) {
      possibleCycleRootLocked(tail);
      CC_UNLOCK();
      return;
    }
    removeBufferedRootLocked(tail);
    CC_UNLOCK();
    IDRIS2_INC_MEMSTAT(n_freed);
    constr = (Value_Constructor *)tail;
  }
}

void idris2_removeReference(Value *elem) {
  IDRIS2_INC_MEMSTAT(n_removeReference);
  /* Safepoint poll removed: removeReference can be called with uncounted raw
   * Value* pointers live on the C stack.  Polling here would allow the cycle
   * collector to trial-delete those objects → use-after-free.  Instead, polls
   * are emitted at function entry in generated code (Phase 4) where the only
   * live heap references are fully refcounted arguments and locals. */
  if (!elem || idris2_vp_is_unboxed(elem))
    return;
  else if (atomic_load_explicit(&elem->header.refCounter,
                                memory_order_relaxed) ==
           IDRIS2_VP_REFCOUNTER_MAX) {
    IDRIS2_INC_MEMSTAT(n_tried_to_kill_immortals);
    return;
  } else {
#ifndef IDRIS2_NO_THREADS
    /* Fast path for non-cyclable leaf types: no CC_LOCK required.
     *
     * The slow path's CC_LOCK-before-fetch_sub prevents this race:
     *   T0: fetch_sub (2→1) → calls possibleCycleRoot → reads elem->header.tag
     *   T1: fetch_sub (1→0) → calls IDRIS2_FREE(elem)                → UAF
     *
     * Leaf types are never in cc_can_be_root (CLOSURE/CONSTRUCTOR/IOREF/ARRAY/
     * GC_POINTER), so possibleCycleRoot is always a no-op for them.  Reading
     * the tag BEFORE our fetch_sub is safe: we still hold our reference so
     * rc≥1 and the object is alive.  After the lock-free fetch_sub:
     *   old_rc > 1: object stays alive; no possibleCycleRoot call needed.
     *   old_rc == 1: we own the free; no other thread races on a leaf type
     *                because nobody calls possibleCycleRoot for leaf types.
     * Leaf types carry no Value* children, so no recursive removeReference and
     * no need to guard collectCycles. */
    {
      uint8_t tag = elem->header.tag; /* safe: we hold a ref, rc≥1 */
      uint32_t leaf_rc;
      switch (tag) {
      case BITS32_TAG:
      case BITS64_TAG:
      case INT32_TAG:
      case INT64_TAG:
      case DOUBLE_TAG:
      case POINTER_TAG:
        leaf_rc = atomic_fetch_sub_explicit(&elem->header.refCounter, 1,
                                            memory_order_acq_rel);
        if (leaf_rc == 1) {
          IDRIS2_INC_MEMSTAT(n_freed);
          IDRIS2_FREE(elem);
        }
        return;
      case INTEGER_TAG:
        leaf_rc = atomic_fetch_sub_explicit(&elem->header.refCounter, 1,
                                            memory_order_acq_rel);
        if (leaf_rc == 1) {
          IDRIS2_INC_MEMSTAT(n_freed);
#ifndef IDRIS2_NO_GMP
          if (!IDRIS2_INT_IS_SMALL((Value_Integer *)elem))
            mpz_clear(IDRIS2_INT_MPZ((Value_Integer *)elem));
#endif
          IDRIS2_FREE(elem);
        }
        return;
      case STRING_TAG:
        leaf_rc = atomic_fetch_sub_explicit(&elem->header.refCounter, 1,
                                            memory_order_acq_rel);
        if (leaf_rc == 1) {
          IDRIS2_INC_MEMSTAT(n_freed);
          IDRIS2_FREE(((Value_String *)elem)->str);
          IDRIS2_FREE(elem);
        }
        return;
      case BUFFER_TAG:
        leaf_rc = atomic_fetch_sub_explicit(&elem->header.refCounter, 1,
                                            memory_order_acq_rel);
        if (leaf_rc == 1) {
          IDRIS2_INC_MEMSTAT(n_freed);
          IDRIS2_FREE(((Value_Buffer *)elem)->buffer);
          IDRIS2_FREE(elem);
        }
        return;
      default:
        break; /* cycle-candidate type → fall through to slow path */
      }
    }
#endif /* !IDRIS2_NO_THREADS */

    /* Slow path: cycle-candidate type or IDRIS2_NO_THREADS build.
     * Acquire cc_lock *before* the atomic decrement so that the
     * possibleCycleRoot path and the free path are mutually exclusive.
     *
     * Without this guard, T0 (fetch_sub: 2→1, old=2 → possibleCycleRoot) and
     * T1 (fetch_sub: 1→0, old=1 → free) race: T0 reads elem->header.tag
     * inside cc_can_be_root while T1 simultaneously calls IDRIS2_FREE —
     * a heap-use-after-free.  Serialising both decisions through cc_lock
     * eliminates the race: whichever thread acquires cc_lock first performs
     * its fetch_sub and acts; the other thread then sees the updated rc.
     *
     * Performance note: cc_lock is a recursive per-thread mutex, so
     * re-entrant calls from recursive removeReference (child frees) just
     * increment cc_lock_depth without blocking. */
    CC_LOCK();
    uint32_t _old_rc = atomic_fetch_sub_explicit(&elem->header.refCounter, 1,
                                                 memory_order_acq_rel);
    if (_old_rc != 1) {
      /* rc dropped from >=2 to >=1: buffer it before releasing the lock. */
      possibleCycleRootLocked(elem);
      CC_UNLOCK();
      /* Only trigger the cycle collector at the outermost removeReference
       * call. Triggering it mid-recursion lets markGrey trial-decrement
       * refcounts of objects that the ongoing recursive free is still
       * iterating over, leading to double-frees and use-after-free errors. */
      if (CC_ROOTS_LEN_HINT() >= CC_ROOTS_THRESHOLD &&
          idris2_removeRef_depth == 0 && idris2_cc_lock_depth == 0)
        idris2_collectCycles();
      return;
    }
    /* rc dropped to 0: we own the free.  Remove elem from cc_roots while
     * cc_lock is still held so the cycle collector cannot visit elem after
     * we release the lock. */
    removeBufferedRootLocked(elem);
    CC_UNLOCK();

    /* Free children outside cc_lock.  Each child's removeReference will
     * acquire cc_lock for its own decision, which is safe and correct. */
    idris2_removeRef_depth++;
    IDRIS2_INC_MEMSTAT(n_freed);
    switch (elem->header.tag) {
    case BITS32_TAG:
    case BITS64_TAG:
    case INT32_TAG:
    case INT64_TAG:
      /* nothing to delete, added for sake of completeness */
      break;
    case INTEGER_TAG:
#ifndef IDRIS2_NO_GMP
      if (!IDRIS2_INT_IS_SMALL((Value_Integer *)elem))
        mpz_clear(IDRIS2_INT_MPZ((Value_Integer *)elem));
#endif
      break;

    case DOUBLE_TAG:
      /* nothing to delete, added for sake of completeness */
      break;

    case STRING_TAG:
      IDRIS2_FREE(((Value_String *)elem)->str);
      break;

    case CLOSURE_TAG: {
      Value_Closure *cl = (Value_Closure *)elem;
      for (int i = 0; i < cl->filled; ++i)
        idris2_removeReference(cl->args[i]);
      break;
    }

    case INLINE_BITS64_CONS_TAG:
    case CONSTRUCTOR_TAG:
      releaseConstructorTail((Value_Constructor *)elem);
      goto children_released;

    case IOREF_TAG:
      idris2_removeReference(
          atomic_load_explicit(&((Value_IORef *)elem)->v, memory_order_relaxed));
      break;

    case BUFFER_TAG: {
      Value_Buffer *b = (Value_Buffer *)elem;
      IDRIS2_FREE(b->buffer);
      break;
    }

    case ARRAY_TAG: {
      Value_Array *a = (Value_Array *)elem;
      for (int i = 0; i < a->capacity; i++) {
        idris2_removeReference(
            atomic_load_explicit(&a->arr[i], memory_order_relaxed));
      }
      IDRIS2_FREE(a->arr);
      break;
    }
    case POINTER_TAG:
      /* nothing to delete, added for sake of completeness */
      break;

    case GC_POINTER_TAG: {
      Value_GCPointer *vPtr = (Value_GCPointer *)elem;
      if (vPtr->onCollectFct) {
        Value *closure1 =
            idris2_apply_closure((Value *)vPtr->onCollectFct, (Value *)vPtr->p);
        Value *fin_result = idris2_apply_closure(closure1, NULL);
        idris2_removeReference(fin_result);
      } else {
        /* A cyclic finalizer already ran and detached its closure. */
        idris2_removeReference((Value *)vPtr->p);
      }
      /* apply_closure transfers both the finalizer and pointer references
       * to the call. The finalizer has already consumed the pointer wrapper;
       * releasing it here again is a use-after-free. */
      break;
    }

#ifndef IDRIS2_NO_THREADS
    case MUTEX_TAG: {
      Value_Mutex *m = (Value_Mutex *)elem;
      pthread_mutex_destroy(m->mutex);
      IDRIS2_FREE(m->mutex);
      break;
    }

    case CONDITION_TAG: {
      Value_Condition *c = (Value_Condition *)elem;
      pthread_cond_destroy(c->cond);
      IDRIS2_FREE(c->cond);
      break;
    }

    case THREAD_TAG:
      /* pthread_t is embedded by value; nothing extra to free. */
      break;

    case SEMAPHORE_TAG: {
      Value_Semaphore *s = (Value_Semaphore *)elem;
      pthread_cond_destroy(&s->cond);
      pthread_mutex_destroy(&s->mutex);
      break;
    }

    case BARRIER_TAG: {
      Value_Barrier *b = (Value_Barrier *)elem;
      pthread_cond_destroy(&b->cond);
      pthread_mutex_destroy(&b->mutex);
      break;
    }
#endif /* IDRIS2_NO_THREADS */

    default:
      break;
    }
    IDRIS2_FREE(elem);
  children_released:
    idris2_removeRef_depth--;
    /* Now that we've fully unwound to the outermost call, run any deferred
     * cycle collection that was held back to avoid mid-recursion corruption.
     * Also skip if cc_mutex is held: collectCycles would deadlock (see
     * idris2_cc_lock_depth comment above). */
    if (idris2_removeRef_depth == 0 && idris2_cc_lock_depth == 0 &&
        CC_ROOTS_LEN_HINT() >= CC_ROOTS_THRESHOLD)
      idris2_collectCycles();
  }
}

// /////////////////////////////////////////////////////////////////////////
// PRE-DEFINED VLAUES

#define IDRIS2_MK_PREDEFINED_INT_10(t, n)                                      \
  {IDRIS2_STOCKVAL(t), (n + 0)}, {IDRIS2_STOCKVAL(t), (n + 1)},                \
      {IDRIS2_STOCKVAL(t), (n + 2)}, {IDRIS2_STOCKVAL(t), (n + 3)},            \
      {IDRIS2_STOCKVAL(t), (n + 4)}, {IDRIS2_STOCKVAL(t), (n + 5)},            \
      {IDRIS2_STOCKVAL(t), (n + 6)}, {IDRIS2_STOCKVAL(t), (n + 7)},            \
      {IDRIS2_STOCKVAL(t), (n + 8)}, {                                         \
    IDRIS2_STOCKVAL(t), (n + 9)                                                \
  }
Value_Int64 const idris2_predefined_Int64[100] = {
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 0),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 10),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 20),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 30),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 40),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 50),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 60),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 70),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 80),
    IDRIS2_MK_PREDEFINED_INT_10(INT64_TAG, 90)};

Value_Bits64 const idris2_predefined_Bits64[100] = {
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 0),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 10),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 20),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 30),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 40),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 50),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 60),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 70),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 80),
    IDRIS2_MK_PREDEFINED_INT_10(BITS64_TAG, 90)};

Value_String const idris2_predefined_nullstring = {IDRIS2_STOCKVAL(STRING_TAG),
                                                   ""};

#ifndef IDRIS2_NO_GMP
#define IDRIS2_CONST_INTEGER(n)                                                \
  {{IDRIS2_VP_REFCOUNTER_MAX, INTEGER_TAG, IDRIS2_INT_SMALL_BIT},                \
   {.fast = (n)}}
#else
#define IDRIS2_CONST_INTEGER(n) {IDRIS2_STOCKVAL(INTEGER_TAG), (n)}
#endif
#define IDRIS2_CONST_INTEGER_10(n)                                             \
  IDRIS2_CONST_INTEGER((n) + 0), IDRIS2_CONST_INTEGER((n) + 1),                   \
      IDRIS2_CONST_INTEGER((n) + 2), IDRIS2_CONST_INTEGER((n) + 3),               \
      IDRIS2_CONST_INTEGER((n) + 4), IDRIS2_CONST_INTEGER((n) + 5),               \
      IDRIS2_CONST_INTEGER((n) + 6), IDRIS2_CONST_INTEGER((n) + 7),               \
      IDRIS2_CONST_INTEGER((n) + 8), IDRIS2_CONST_INTEGER((n) + 9)

Value_Integer idris2_predefined_Integer[100] = {
    IDRIS2_CONST_INTEGER_10(0),  IDRIS2_CONST_INTEGER_10(10),
    IDRIS2_CONST_INTEGER_10(20), IDRIS2_CONST_INTEGER_10(30),
    IDRIS2_CONST_INTEGER_10(40), IDRIS2_CONST_INTEGER_10(50),
    IDRIS2_CONST_INTEGER_10(60), IDRIS2_CONST_INTEGER_10(70),
    IDRIS2_CONST_INTEGER_10(80), IDRIS2_CONST_INTEGER_10(90)};

#undef IDRIS2_CONST_INTEGER_10
#undef IDRIS2_CONST_INTEGER

Value *idris2_getPredefinedInteger(int n) {
  IDRIS2_REFC_VERIFY(n >= 0 && n < 100,
                     "invalid range of predefined integers.");
  return (Value *)&idris2_predefined_Integer[n];
}
