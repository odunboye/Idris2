#pragma once

#include "idris2_config.h"

#ifndef IDRIS2_NO_GMP
#include <gmp.h>
#else
#include <stdint.h>
#endif

#ifndef IDRIS2_NO_THREADS
#include <pthread.h>
#endif

#include <stdatomic.h>
#include <stdint.h>
#ifndef IDRIS2_NO_STDIO
#include <stdio.h>
#endif
#include <stdlib.h>
#include <string.h>

#include "buffer.h"

#define NO_TAG 0
#define BITS32_TAG 3
#define BITS64_TAG 4
#define INT32_TAG 7
#define INT64_TAG 8
#define INTEGER_TAG 9
#define DOUBLE_TAG 10
#define STRING_TAG 12

#define CLOSURE_TAG 15
#define CONSTRUCTOR_TAG 17
#define INLINE_BITS64_CONS_TAG 18

#define IOREF_TAG 20
#define ARRAY_TAG 21
#define POINTER_TAG 22
#define GC_POINTER_TAG 23
#define BUFFER_TAG 24

#define MUTEX_TAG 30
#define CONDITION_TAG 31
#define THREAD_TAG 32
#define SEMAPHORE_TAG 33
#define BARRIER_TAG 34

typedef struct {
  // Objects that reach the maximum reference count will be immortalized.
  // This 'immortalization' feature is also utilized to prevent statically
  // allocated objects from being destroyed.
  // The counter is atomic so that concurrent threads can share Values safely.
  //
  // Widened from uint16_t to uint32_t (max ~4 billion refs instead of 65535).
  // Previously, heavily-shared values in long-running servers or multi-threaded
  // programs could saturate at UINT16_MAX and be permanently leaked — the
  // immortalization that protects read-only constants became a memory leak for
  // ordinary values that happened to be referenced 65535+ times.
  // NOTE: This is an ABI change.  Rebuild libidris2_refc.a after updating.
#define IDRIS2_VP_REFCOUNTER_MAX UINT32_MAX
  _Atomic uint32_t refCounter;
  uint8_t tag;
  uint8_t reserved;
  /* Set before publishing a fully initialized immutable constructor. Keep
   * separate from reserved, which other mutators update under the CC lock. */
  _Atomic uint8_t acyclic;
} Value_header;
// clang-format off
#define IDRIS2_STOCKVAL(t) {IDRIS2_VP_REFCOUNTER_MAX, t, 0, 0}
// clang-format on

typedef struct {
  Value_header header;
  // `Value` is an "abstract" struct,
  // `Value_Xxx` structs have the same header
  // followed by type-specific payload.
} Value;

/*
We expect at least 4 bytes for `Value_header` alignment, to use bit0 and bit1 of
pointer as flags.

RefC does not have complete static tracking of type information, so types are
identified at runtime using Value_Header's tag field. However, Int that are
pretending to be pointers cannot have that tag, so use that flag to identify
them first. Of course, this flag is not used if it is clear that Value* is
actually an Int. But places like newReference/removeReference require this flag.
 */
// clang-format off
#define idris2_vp_is_unboxed(p) ((uintptr_t)(p) & 3)
// clang-format on

#define idris2_vp_int_shift                                                    \
  ((sizeof(uintptr_t) >= 8 && sizeof(Value *) >= 8) ? 32 : 16)

/* The packed profile uses a different Value ABI on 64-bit targets.
 * Tag 01 is already used by the small integer and Char representations. */
#if defined(IDRIS2_REFC_PACKED_BITS64) && UINTPTR_MAX == UINT64_MAX
#define IDRIS2_REFC_HAS_PACKED_BITS64 1
#define IDRIS2_REFC_BITS64_TAG ((uintptr_t)2)
static inline int idris2_vp_is_packed_bits64(const Value *value) {
  return ((uintptr_t)value & 3u) == IDRIS2_REFC_BITS64_TAG;
}
#else
#define IDRIS2_REFC_HAS_PACKED_BITS64 0
#endif

#if !defined(UINTPTR_WIDTH)
#define idris2_vp_to_Bits32(p)                                                 \
  ((idris2_vp_int_shift == 16)                                                 \
       ? (((Value_Bits32 *)(p))->ui32)                                         \
       : ((uint32_t)((uintptr_t)(p) >> idris2_vp_int_shift)))
#define idris2_vp_to_Int32(p)                                                  \
  ((idris2_vp_int_shift == 16)                                                 \
       ? (((Value_Int32 *)(p))->i32)                                           \
       : ((int32_t)((uintptr_t)(p) >> idris2_vp_int_shift)))

#elif UINTPTR_WIDTH >= 64
// NOTE: We stole two bits from pointer. So, even if we have 64-bit CPU,
//  A full-width Int64 or Bits64 cannot fit in a tagged value.
#define idris2_vp_to_Bits32(p)                                                 \
  ((uint32_t)((uintptr_t)(p) >> idris2_vp_int_shift))
#define idris2_vp_to_Int32(p) ((int32_t)((uintptr_t)(p) >> idris2_vp_int_shift))

#elif UINTPTR_WIDTH >= 32
#define idris2_vp_to_Bits32(p) (((Value_Bits32 *)(p))->ui32)
#define idris2_vp_to_Int32(p) (((Value_Int32 *)(p))->i32)

#else
#error "unsupported uintptr_t width"
#endif

#define idris2_vp_to_Bits16(p)                                                 \
  ((uint16_t)((uintptr_t)(p) >> idris2_vp_int_shift))
#define idris2_vp_to_Bits8(p) ((uint8_t)((uintptr_t)(p) >> idris2_vp_int_shift))
#define idris2_vp_to_Int64(p) (((Value_Int64 *)(p))->i64)
#define idris2_vp_to_Int16(p) ((int16_t)((uintptr_t)(p) >> idris2_vp_int_shift))
#define idris2_vp_to_Int8(p) ((int8_t)((uintptr_t)(p) >> idris2_vp_int_shift))
#define idris2_vp_to_Char(p) ((uint32_t)((uintptr_t)(p) >> idris2_vp_int_shift))
#define idris2_vp_to_Double(p) (((Value_Double *)(p))->d)
#define idris2_vp_to_Bool(p) (idris2_vp_to_Int8(p))

typedef struct {
  Value_header header;
  uint32_t ui32;
} Value_Bits32;

typedef struct {
  Value_header header;
  uint64_t ui64;
} Value_Bits64;

static inline uint64_t idris2_vp_to_Bits64(const Value *value) {
#if IDRIS2_REFC_HAS_PACKED_BITS64
  if (idris2_vp_is_packed_bits64(value))
    return (uint64_t)((uintptr_t)value >> 2);
#endif
  return ((const Value_Bits64 *)value)->ui64;
}

typedef struct {
  Value_header header;
  int32_t i32;
} Value_Int32;

typedef struct {
  Value_header header;
  int64_t i64;
} Value_Int64;

typedef struct {
  Value_header header;
#ifndef IDRIS2_NO_GMP
  /* header.reserved bit 7 selects val.fast rather than val.mpz.
   * Bits 0..2 belong to cycle-collector colour/buffering state.
   * The small-integer fast path,
   *                         no mpz_init/mpz_clear overhead) */
  union {
    mpz_t mpz;
    int64_t fast;
  } val;
#define IDRIS2_INT_SMALL_BIT 0x80u
#define IDRIS2_INT_IS_SMALL(v) ((v)->header.reserved & IDRIS2_INT_SMALL_BIT)
#define IDRIS2_INT_MPZ(v) ((v)->val.mpz)
#define IDRIS2_INT_FAST(v) ((v)->val.fast)
#else
  int64_t i; /* IDRIS2_NO_GMP: Integer backed by 64-bit signed integer */
#endif
} Value_Integer;

typedef struct {
  Value_header header;
  double d;
} Value_Double;

typedef struct {
  Value_header header;
  char *str;
} Value_String;

typedef struct {
  Value_header header;
  int32_t total;
  int32_t tag;
  char const *name;
  Value *args[];
} Value_Constructor;

/* ClosureFun: canonical storage type for closure function pointers.
 * Full typedef lives in memoryManagement.h; replicated here so
 * Value_Closure is self-contained without a forward-declaration cycle. */
#ifndef CLOSUREFUN_DEFINED
#define CLOSUREFUN_DEFINED
typedef Value *(*ClosureFun)(void);
#endif

typedef struct {
  Value_header header;
  // function type depends on arity, see idris2_dispatch_closure
  ClosureFun f;
  uint8_t arity;
  uint8_t filled; // length of args.
  Value *args[];
} Value_Closure;

typedef struct {
  Value_header header;
  /* Atomic so that prim__readIORef's atomic_load and prim__writeIORef's
   * atomic_exchange are race-free against each other and against concurrent
   * collector traversal under cc_lock.  Sized and aligned identically to
   * Value* on the platforms RefC supports (lock-free atomic pointer). */
  _Atomic(Value *) v;
} Value_IORef;

typedef struct {
  Value_header header;
  void *p;
} Value_Pointer;

typedef struct {
  Value_header header;
  Value_Pointer *p;
  Value_Closure *onCollectFct;
} Value_GCPointer;

typedef struct {
  Value_header header;
  int capacity;
  /* Each slot is _Atomic so prim__arrayGet's atomic_load and prim__arraySet's
   * atomic_exchange race-free with each other and with concurrent collector
   * traversal under cc_lock.  arr itself is malloc'd as an array of
   * _Atomic(Value*); the type forces all access through atomic operations. */
  _Atomic(Value *) *arr;
} Value_Array;

typedef struct {
  Value_header header;
  Buffer *buffer;
} Value_Buffer;

#ifndef IDRIS2_NO_THREADS
/* Thread-related types: only compiled when threading is enabled. */
typedef struct {
  Value_header header;
  pthread_mutex_t *mutex;
} Value_Mutex;

typedef struct {
  Value_header header;
  pthread_cond_t *cond;
} Value_Condition;

typedef struct {
  Value_header header;
  pthread_t thread;
} Value_Thread;

/* Semaphore implemented via mutex + condvar for portability (pthread_barrier_t
   and unnamed sem_t are not available on all platforms, e.g. macOS). */
typedef struct {
  Value_header header;
  pthread_mutex_t mutex;
  pthread_cond_t cond;
  int count;
} Value_Semaphore;

typedef struct {
  Value_header header;
  pthread_mutex_t mutex;
  pthread_cond_t cond;
  int total;      /* number of threads that must arrive */
  int arrived;    /* number that have arrived so far in this phase */
  int generation; /* incremented each time the barrier completes a phase */
} Value_Barrier;
#endif /* IDRIS2_NO_THREADS */

void idris2_dumpMemoryStats(void);
