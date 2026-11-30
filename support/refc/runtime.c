#include "runtime.h"
#include "_datatypes.h"
#include "idris2_config.h"
#include "memoryManagement.h"
#include "refc_util.h"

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
static inline Value *idris2_dispatch_closure(Value_Closure *clo) {
  Value **const xs = clo->args;

  switch (clo->arity) {
  default:
    return (*(FUNStar)clo->f)(xs);

  case 0:
    return (*(FUN0)clo->f)();
  case 1:
    return (*(FUN1)clo->f)(xs[0]);
  case 2:
    return (*(FUN2)clo->f)(xs[0], xs[1]);
  case 3:
    return (*(FUN3)clo->f)(xs[0], xs[1], xs[2]);
  case 4:
    return (*(FUN4)clo->f)(xs[0], xs[1], xs[2], xs[3]);
  case 5:
    return (*(FUN5)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4]);
  case 6:
    return (*(FUN6)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5]);
  case 7:
    return (*(FUN7)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6]);
  case 8:
    return (*(FUN8)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                           xs[7]);
  case 9:
    return (*(FUN9)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                           xs[7], xs[8]);
  case 10:
    return (*(FUN10)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9]);
  case 11:
    return (*(FUN11)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10]);
  case 12:
    return (*(FUN12)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11]);
  case 13:
    return (*(FUN13)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12]);
  case 14:
    return (*(FUN14)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12],
                            xs[13]);
  case 15:
    return (*(FUN15)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
                            xs[7], xs[8], xs[9], xs[10], xs[11], xs[12], xs[13],
                            xs[14]);
  case 16:
    return (*(FUN16)clo->f)(xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6],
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

    it = idris2_dispatch_closure(clos);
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

Value *idris2_tailcall_apply_closure(Value *_clos, Value *arg) {
  // create a new closure and copy args.
  Value_Closure *clos = (Value_Closure *)_clos;
  Value_Closure *newclos = idris2_mkClosure(
      clos->f, clos->arity, clos->filled + 1 /* expanding a payload */);

  /* Relaxed load: we only need the threshold (<=1 vs >1) to decide whether
   * to bump arg refcounts; the actual decrement below is the synchronising
   * event. */
  uint32_t rc = atomic_load_explicit(&clos->header.refCounter,
                                     memory_order_relaxed);
  if (rc <= 1) {
    memcpy(newclos->args, clos->args, sizeof(Value *) * clos->filled);
  } else {
    // if the closure has multiple references, then apply newReference to
    // arguments to avoid premature clearing of arguments
    for (int i = 0; i < clos->filled; ++i)
      newclos->args[i] = idris2_newReference(clos->args[i]);
  }
  newclos->args[clos->filled] = arg; // add argument to new arglist

  /* Skip immortal values — see the matching comment in idris2_trampoline. */
  if (rc != IDRIS2_VP_REFCOUNTER_MAX) {
    uint32_t old = atomic_fetch_sub_explicit(&clos->header.refCounter, 1,
                                             memory_order_acq_rel);
    if (old == 1) {
      idris2_cc_remove_if_buffered((Value *)clos);
      IDRIS2_FREE(clos);
    }
  }

  return (Value *)newclos;
}

Value *idris2_apply_closure(Value *_clos, Value *arg) {
  return idris2_trampoline(idris2_tailcall_apply_closure(_clos, arg));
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
