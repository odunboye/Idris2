#include "runtime.h"
#include "_datatypes.h"
#include "idris2_config.h"
#include "memoryManagement.h"
#include "refc_util.h"

#include <stdbool.h>

#ifndef IDRIS2_NO_THREADS
#include <pthread.h>

static pthread_mutex_t callback_allocator = PTHREAD_MUTEX_INITIALIZER;

void idris2_lock_callback_allocator(void) {
  IDRIS2_REFC_VERIFY(pthread_mutex_lock(&callback_allocator) == 0,
                     "RefC could not lock the callback allocator");
}

void idris2_unlock_callback_allocator(void) {
  IDRIS2_REFC_VERIFY(pthread_mutex_unlock(&callback_allocator) == 0,
                     "RefC could not unlock the callback allocator");
}
#else
void idris2_lock_callback_allocator(void) {}
void idris2_unlock_callback_allocator(void) {}
#endif

void idris2_missing_ffi(void) {
  IDRIS2_WRITE_STDERR(
      "ERROR: A foreign function was called that has no implementation\n"
      "for the RefC backend.  Add a\n"
      "  %foreign \"C:your_function_name\"\n"
      "or\n"
      "  %foreign \"RefC:your_function_name\"\n"
      "declaration to provide an implementation.\n");
  IDRIS2_ABORT();
}

typedef Value *(*const FUN0)(void);
typedef Value *(*const FUN1)(Value *);
typedef Value *(*const FUN2)(Value *, Value *);
typedef Value *(*const FUN3)(Value *, Value *, Value *);
typedef Value *(*const FUN4)(Value *, Value *, Value *, Value *);
typedef Value *(*const FUN5)(Value *, Value *, Value *, Value *, Value *);
typedef Value *(*const FUN6)(Value *, Value *, Value *, Value *, Value *,
                             Value *);
typedef Value *(*const FUN7)(Value *, Value *, Value *, Value *, Value *,
                             Value *, Value *);
typedef Value *(*const FUN8)(Value *, Value *, Value *, Value *, Value *,
                             Value *, Value *, Value *);
typedef Value *(*const FUN9)(Value *, Value *, Value *, Value *, Value *,
                             Value *, Value *, Value *, Value *);
typedef Value *(*const FUN10)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *);
typedef Value *(*const FUN11)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *);
typedef Value *(*const FUN12)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *);
typedef Value *(*const FUN13)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *);
typedef Value *(*const FUN14)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *);
typedef Value *(*const FUN15)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *);
typedef Value *(*const FUN16)(Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *, Value *, Value *, Value *, Value *,
                              Value *);
typedef Value *(*const FUNStar)(Value **);

/* The closure dispatch below intentionally casts ClosureFun (Value*(*)()) to
 * FUN1..FUN16 (Value*(*)(Value*, ...)) to implement runtime-arity dispatch.
 *
 * This is formally undefined behaviour under the C standard (incompatible
 * function pointer types), but is safe in practice because:
 *   (a) All targeted platforms (x86-64, AArch64, RISC-V, WASM) use a single
 *       calling convention where extra arguments are passed in registers or on
 *       the stack and a callee that accepts fewer arguments simply ignores them.
 *   (b) The codegen guarantees that every closure is called with exactly the
 *       arity it was created with, so no mismatch can arise at runtime.
 *   (c) LTO/devirtualization cannot see through the cast at this call site
 *       because the function pointer is stored in a struct and loaded at
 *       runtime; no compiler currently optimises across such a cast.
 *
 * The pragmas below suppress -Wcast-function-type / -Wcast-function-type-mismatch
 * only for this function so the rest of the codebase still gets the warning. */
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wcast-function-type-mismatch"
#elif defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wcast-function-type"
#endif
static inline Value *idris2_dispatch_closure(ClosureFun f, uint8_t arity,
                                             Value **xs) {
  switch (arity) {
  default:
    return (*(FUNStar)f)(xs);

  case 0:
    return (*(FUN0)f)();
  case 1:
    return (*(FUN1)f)(xs[0]);
  case 2:
    return (*(FUN2)f)(xs[0], xs[1]);
  case 3:
    return (*(FUN3)f)(xs[0], xs[1], xs[2]);
  case 4:
    return (*(FUN4)f)(xs[0], xs[1], xs[2], xs[3]);
  case 5:
    return (*(FUN5)f)(xs[0], xs[1], xs[2], xs[3], xs[4]);
  case 6:
    return (*(FUN6)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5]);
  case 7:
    return (*(FUN7)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6]);
  case 8:
    return (*(FUN8)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                           xs[7]);
  case 9:
    return (*(FUN9)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                           xs[7], xs[8]);
  case 10:
    return (*(FUN10)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9]);
  case 11:
    return (*(FUN11)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10]);
  case 12:
    return (*(FUN12)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11]);
  case 13:
    return (*(FUN13)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12]);
  case 14:
    return (*(FUN14)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12],
                            xs[13]);
  case 15:
    return (*(FUN15)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12], xs[13],
                            xs[14]);
  case 16:
    return (*(FUN16)f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12], xs[13],
                            xs[14], xs[15]);
  }
}
#if defined(__clang__)
#pragma clang diagnostic pop
#elif defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

Value *idris2_trampoline(Value *it) {
  while (it && !idris2_vp_is_unboxed(it) && it->header.tag == CLOSURE_TAG) {
    Value_Closure *clos = (Value_Closure *)it;
    if (clos->filled < clos->arity)
      break;

    it = idris2_dispatch_closure(clos->f, clos->arity, clos->args);
    /* Atomic decrement: fetch_sub returns the value *before* the sub, so
     * an old value of 1 means we just dropped the last reference and own
     * the free.  memory_order_acq_rel pairs with any prior release that
     * published state into this closure.  Skip immortal values — a blind
     * decrement would demote UINT32_MAX to UINT32_MAX-1 and lose immortal
     * status permanently.  This matches the pattern in
     * idris2_removeReference and CC_CHILD_DEC. */
    uint32_t rc = atomic_load_explicit(&clos->header.refCounter,
                                       memory_order_relaxed);
    if (rc == IDRIS2_VP_REFCOUNTER_MAX)
      continue;
    uint32_t old = atomic_fetch_sub_explicit(&clos->header.refCounter, 1,
                                             memory_order_acq_rel);
    if (old == 1) {
      idris2_cc_remove_if_buffered((Value *)clos);
      IDRIS2_FREE(clos);
    }
  }
  return it;
}

/* Consume one reference to the closure and give the caller ownership of
 * every capture. Shared closures retain their original references. */
static void idris2_take_closure_args(Value_Closure *clos, Value **args) {
  if (atomic_load_explicit(&clos->header.refCounter, memory_order_acquire) == 1) {
    memcpy(args, clos->args, sizeof(Value *) * clos->filled);
    idris2_cc_remove_if_buffered((Value *)clos);
    IDRIS2_FREE(clos);
  } else {
    for (int i = 0; i < clos->filled; ++i)
      args[i] = idris2_newReference(clos->args[i]);
    idris2_removeReference((Value *)clos);
  }
}

Value *idris2_tailcall_apply_closure(Value *_clos, Value *arg) {
  Value_Closure *clos = (Value_Closure *)_clos;
  uint8_t filled = clos->filled;
  Value_Closure *newclos = idris2_mkClosure(clos->f, clos->arity, filled + 1);
  idris2_take_closure_args(clos, newclos->args);
  newclos->args[filled] = arg;
  return (Value *)newclos;
}

Value *idris2_apply_closure(Value *_clos, Value *arg) {
  Value_Closure *clos = (Value_Closure *)_clos;
  uint8_t arity = clos->arity;
  uint8_t filled = clos->filled;
  if (arity <= 16 && filled + 1 == arity) {
    ClosureFun f = clos->f;
    Value *args[16];
    idris2_take_closure_args(clos, args);
    args[filled] = arg;
    return idris2_trampoline(idris2_dispatch_closure(f, arity, args));
  }
  return idris2_trampoline(idris2_tailcall_apply_closure(_clos, arg));
}

Value *idris2_apply_closure2(Value *value, Value *first, Value *second) {
  Value_Closure *clos = (Value_Closure *)value;
  uint8_t arity = clos->arity;
  uint8_t filled = clos->filled;
  if (arity <= 16 && filled + 2 == arity) {
    ClosureFun f = clos->f;
    Value *args[16];
    idris2_take_closure_args(clos, args);
    args[filled] = first;
    args[filled + 1] = second;
    return idris2_trampoline(idris2_dispatch_closure(f, arity, args));
  }
  return idris2_apply_closure(idris2_apply_closure(value, first), second);
}

void idris2_removeReuseConstructor(Value_Constructor *constr) {
  if (!constr) {
    return;
  }
  /* Immortal values must not be decremented — see the matching guard in
   * idris2_trampoline. */
  uint32_t rc = atomic_load_explicit(&constr->header.refCounter,
                                     memory_order_relaxed);
  if (rc == IDRIS2_VP_REFCOUNTER_MAX)
    return;
  /* Atomic decrement; fetch_sub returns the pre-decrement value.  An old
   * value of 0 indicates double-free (the VERIFY previously caught this
   * non-atomically); fold both the check and the decrement into one op. */
  uint32_t old = atomic_fetch_sub_explicit(&constr->header.refCounter, 1,
                                           memory_order_acq_rel);
  IDRIS2_REFC_VERIFY(old > 0, "refCounter underflow");
  if (old == 1) {
    idris2_cc_remove_if_buffered((Value *)constr);
    IDRIS2_FREE(constr);
  }
}

int idris2_extractInt(Value *v) {
#if IDRIS2_REFC_HAS_PACKED_BITS64
  if (idris2_vp_is_packed_bits64(v))
    return (int)idris2_vp_to_Bits64(v);
#endif
  if (idris2_vp_is_unboxed(v))
    return (int)((uintptr_t)(v) >> idris2_vp_int_shift);

  switch (v->header.tag) {
  case BITS32_TAG:
    return (int)idris2_vp_to_Bits32(v);
  case BITS64_TAG:
    return (int)idris2_vp_to_Bits64(v);
  case INT32_TAG:
    return (int)idris2_vp_to_Bits32(v);
  case INT64_TAG:
    return (int)idris2_vp_to_Int64(v);
  case INTEGER_TAG:
#ifndef IDRIS2_NO_GMP
    return IDRIS2_INT_IS_SMALL((Value_Integer *)v)
               ? (int)IDRIS2_INT_FAST((Value_Integer *)v)
               : (int)mpz_get_si(IDRIS2_INT_MPZ((Value_Integer *)v));
#else
    return (int)((Value_Integer *)v)->i;
#endif
  case DOUBLE_TAG:
    return (int)idris2_vp_to_Double(v);
  default:
    return -1;
  }
}
