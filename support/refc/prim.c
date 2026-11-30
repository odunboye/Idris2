#include "prim.h"
#include "idris2_config.h"
#include "memoryManagement.h"
#include "refc_util.h"
#include <errno.h>
#include <stdatomic.h>
#include <string.h>

/* 'erased' and '_world' parameters must match the Idris calling convention
 * even when unused at the C level.  GCC requires __attribute__((unused)) to
 * appear after the declarator name, but the IDRIS2_UNUSED macro is placed
 * before it for readability.  Silence -Wunused-parameter for this file. */
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"

Value *idris2_Data_IORef_prim__newIORef(Value *IDRIS2_UNUSED erased,
                                        Value *input_value,
                                        Value *IDRIS2_UNUSED _world) {
  Value_IORef *ioRef = IDRIS2_NEW_VALUE(Value_IORef);
  ioRef->header.tag = IOREF_TAG;
  /* Caller transfers ownership of input_value to us (callee-consumes
   * convention).  Store the transferred reference directly — no extra
   * newReference needed. */
  atomic_init(&ioRef->v, input_value);
  return (Value *)ioRef;
}

/* Read an IORef cell.
 *
 * The previous macro `idris2_newReference(((Value_IORef *)ioref)->v)` did
 * a non-atomic load-then-increment: a concurrent writeIORef could swap
 * ->v and call removeReference on the old pointer between the load and
 * the increment, freeing the value out from under the reader.
 *
 * Phase 1 fix: atomic_load gives a torn-write-free pointer, and the
 * brief cc_lock around load+incref serializes us against concurrent
 * writeIORef's atomic_exchange. The writer releases cc_lock before
 * removing the displaced reference: every reader of that old pointer
 * has already retained it, and new readers can only see its replacement.
 * This is necessary even for leaf payloads whose decref fast path does
 * not acquire cc_lock. No user finalizer runs while publication is locked. */
Value *idris2_Data_IORef_prim__readIORef(Value *IDRIS2_UNUSED erased,
                                         Value *_ioref,
                                         Value *IDRIS2_UNUSED _world) {
  Value_IORef *ioref = (Value_IORef *)_ioref;
  idris2_cc_lock();
  Value *cur = atomic_load_explicit(&ioref->v, memory_order_acquire);
  Value *result = idris2_newReference(cur);
  idris2_cc_unlock();
  return result;
}

/* Swap an IORef cell.
 *
 * The previous code did `old = ioref->v; ioref->v = new; removeReference(old)`
 * which is a non-atomic RMW: two concurrent writers could both observe the
 * same `old`, both store their `new` (one lost), and both call
 * removeReference(old) — producing a double-free.
 *
 * atomic_exchange swaps ->v and returns the previous value atomically,
 * so the writer-vs-writer race is eliminated structurally.
 *
 * Ownership: new_value is caller-transferred (callee-consumes convention).
 * We store it directly as the new IORef slot value — no extra newReference.
 * The displaced old value is released via removeReference. */
Value *idris2_Data_IORef_prim__writeIORef(Value *IDRIS2_UNUSED erased,
                                          Value *_ioref, Value *new_value,
                                          Value *IDRIS2_UNUSED _world) {
  Value_IORef *ioref = (Value_IORef *)_ioref;
  /* Caller transfers ownership of new_value.  Store the transferred
   * reference directly — no extra newReference needed. */
  /* Serialize publication with readers' load+retain window. Release the
   * lock BEFORE decref: finalizers may run user code and block or fork. */
  idris2_cc_lock();
  Value *old =
      atomic_exchange_explicit(&ioref->v, new_value, memory_order_acq_rel);
  idris2_cc_unlock();
  idris2_removeReference(old);
  return NULL;
}

// -----------------------------------
//       System operations
// -----------------------------------

Value_String const idris2_predefined_osstring = {IDRIS2_STOCKVAL(STRING_TAG),
#ifdef _WIN32
                                                 "windows"
#elif _WIN64
                                                 "windows"
#elif __APPLE__ || __MACH__
                                                 "macOS"
#elif __linux__
                                                 "Linux"
#elif __FreeBSD__
                                                 "FreeBSD"
#elif __OpenBSD__
                                                 "OpenBSD"
#elif __NetBSD__
                                                 "NetBSD"
#elif __DragonFly__
                                                 "DragonFly"
#elif __unix || __unix__
                                                 "Unix"
#else
                                                 "Other"
#endif
};

// NOTE: The codegen is obviously determined at compile time,
//       so the backend should optimize it by replacing it with a constant.
//       It would probably also be useful for conditional compilation.
Value_String const idris2_predefined_codegenstring = {
    IDRIS2_STOCKVAL(STRING_TAG), "refc"};

Value *idris2_crash(Value *msg) {
  Value_String *str = (Value_String *)msg;
  IDRIS2_WRITE_STDERR("ERROR: ");
  IDRIS2_WRITE_STDERR(str->str);
  IDRIS2_WRITE_STDERR("\n");
  /* Use IDRIS2_ABORT so that IDRIS2_NO_STDIO / custom abort hooks are
   * honoured, matching the pattern used by IDRIS2_REFC_VERIFY.
   * Previously this called exit(1) directly, bypassing the hook. */
  IDRIS2_ABORT();
}

/* Compare a signed-width literal without parsing a decimal string.
 * mpz_export also works where C long is only 32 bits. */
int idris2_integer_eq_int64(Value *v, int64_t lit) {
  Value_Integer *vi = (Value_Integer *)v;
#ifndef IDRIS2_NO_GMP
  if (IDRIS2_INT_IS_SMALL(vi))
    return IDRIS2_INT_FAST(vi) == lit;

  if (mpz_sgn(IDRIS2_INT_MPZ(vi)) != ((lit > 0) - (lit < 0)) ||
      mpz_sizeinbase(IDRIS2_INT_MPZ(vi), 2) > 64)
    return 0;
  uint64_t magnitude = 0;
  mpz_export(&magnitude, NULL, 1, sizeof magnitude, 0, 0, IDRIS2_INT_MPZ(vi));
  uint64_t expected = lit < 0 ? UINT64_C(0) - (uint64_t)lit : (uint64_t)lit;
  return magnitude == expected;
#else
  return vi->i == lit;
#endif
}

/* Compare a Value_Integer against a decimal-string literal.
 * Previously AConstCase used idris2_extractInt (int64_t truncation) for
 * all integer patterns including BI x, silently failing for values outside
 * [-2^63, 2^63-1].  This function does the comparison correctly:
 *   - GMP fast path (small int stored as int64): parse lit and compare
 *   - GMP slow path (full mpz_t): mpz_set_str + mpz_cmp
 *   - no-GMP (Integer backed by int64_t): parse lit, reject overflow */
int idris2_integer_eq_literal(Value *v, const char *lit) {
  Value_Integer *vi = (Value_Integer *)v;
#ifndef IDRIS2_NO_GMP
  if (IDRIS2_INT_IS_SMALL(vi)) {
    /* Stored as int64 fast-path.  Parse the literal as int64 and compare.
     * A literal that overflows int64 cannot equal a small integer. */
    char *end;
    errno = 0;
    long long parsed = strtoll(lit, &end, 10);
    if (errno != 0 || *end != '\0') return 0;
    return ((int64_t)parsed == IDRIS2_INT_FAST(vi)) ? 1 : 0;
  } else {
    /* Full GMP integer. */
    mpz_t tmp;
    mpz_init(tmp);
    int parse_ok = mpz_set_str(tmp, lit, 10);
    int eq = (parse_ok == 0) && (mpz_cmp(IDRIS2_INT_MPZ(vi), tmp) == 0);
    mpz_clear(tmp);
    return eq ? 1 : 0;
  }
#else
  /* IDRIS2_NO_GMP: Integer is backed by int64_t.
   * A literal overflowing int64 cannot match any stored value. */
  char *end;
  errno = 0;
  long long parsed = strtoll(lit, &end, 10);
  if (errno != 0 || *end != '\0') return 0;
  return ((int64_t)parsed == vi->i) ? 1 : 0;
#endif
}

//
//
//
// // -----------------------------------
// //         Array operations
// // -----------------------------------

Value *idris2_Data_IOArray_Prims_prim__newArray(Value *IDRIS2_UNUSED erased,
                                                Value *_length, Value *v,
                                                Value *IDRIS2_UNUSED _word) {
  int length = idris2_vp_to_Int64(_length);
  /* Caller transfers ownership of _length (callee-consumes convention).
   * We've extracted the integer value; release the reference now. */
  idris2_removeReference(_length);
  Value_Array *a = idris2_makeArray(length);

  /* Caller transfers one reference to v.  Each slot needs its own reference.
   * Use newReference for the first (length-1) slots, then store the
   * transferred reference directly in the last slot — no phantom bump.
   * For length == 0 there are no slots; release the transferred reference. */
  if (length == 0) {
    idris2_removeReference(v);
  } else {
    for (int i = 0; i < length - 1; i++) {
      a->arr[i] = idris2_newReference(v);
    }
    /* Consume the transferred reference for the final slot. */
    a->arr[length - 1] = v;
  }

  return (Value *)a;
}

/* Read an array cell.
 *
 * Same race as readIORef: the previous macro
 *   idris2_newReference(((Value_Array *)array)->arr[i])
 * was a non-atomic load-then-increment; concurrent arraySet could free
 * the slot's old value between the load and the increment.  atomic_load
 * gives a torn-write-free pointer, and the brief cc_lock around
 * load+incref serializes against a concurrent arraySet's atomic_exchange
 * + removeReference. */
Value *idris2_Data_IOArray_Prims_prim__arrayGet(Value *IDRIS2_UNUSED erased,
                                                Value *_array, Value *index,
                                                Value *IDRIS2_UNUSED _word) {
  Value_Array *a = (Value_Array *)_array;
  int i = idris2_vp_to_Int64(index);
  idris2_cc_lock();
  Value *cur = atomic_load_explicit(&a->arr[i], memory_order_acquire);
  Value *result = idris2_newReference(cur);
  idris2_cc_unlock();
  return result;
}

/* Write an array cell.
 *
 * The previous code did `removeReference(old); arr[i] = newReference(v);`
 * which is a non-atomic RMW: two concurrent writers could both observe
 * the same old pointer, both call removeReference(old) — double-free.
 * atomic_exchange swaps the slot and returns the previous value
 * atomically, eliminating writer-vs-writer torn writes.
 *
 * Ownership: v is caller-transferred (callee-consumes convention).
 * We store it directly — no extra newReference. */
Value *idris2_Data_IOArray_Prims_prim__arraySet(Value *IDRIS2_UNUSED erased,
                                                Value *_array, Value *index,
                                                Value *v,
                                                Value *IDRIS2_UNUSED _word) {
  Value_Array *a = (Value_Array *)_array;
  int i = idris2_vp_to_Int64(index);
  /* Caller transfers ownership of v.  Store the transferred reference
   * directly — no extra newReference needed. */
  idris2_cc_lock();
  Value *old =
      atomic_exchange_explicit(&a->arr[i], v, memory_order_acq_rel);
  idris2_cc_unlock();
  idris2_removeReference(old);
  return NULL;
}

//
// -----------------------------------
//      Pointer operations
// -----------------------------------

Value *idris2_Prelude_IO_prim__onCollect(Value *IDRIS2_UNUSED _erased,
                                         Value *_anyPtr,
                                         Value *_freeingFunction,
                                         Value *IDRIS2_UNUSED _world) {
  Value_GCPointer *retVal = IDRIS2_NEW_VALUE(Value_GCPointer);
  retVal->header.tag = GC_POINTER_TAG;
  /* Caller transfers ownership of _anyPtr and _freeingFunction
   * (callee-consumes convention).  Store both transferred references
   * directly — no extra newReference needed. */
  retVal->p = (Value_Pointer *)_anyPtr;
  retVal->onCollectFct = (Value_Closure *)_freeingFunction;
  return (Value *)retVal;
}

Value *idris2_Prelude_IO_prim__onCollectAny(Value *_anyPtr,
                                            Value *_freeingFunction,
                                            Value *IDRIS2_UNUSED _world) {
  Value_GCPointer *retVal = IDRIS2_NEW_VALUE(Value_GCPointer);
  retVal->header.tag = GC_POINTER_TAG;
  /* Caller transfers ownership of _anyPtr and _freeingFunction
   * (callee-consumes convention).  Store both transferred references
   * directly — no extra newReference needed. */
  retVal->p = (Value_Pointer *)_anyPtr;
  retVal->onCollectFct = (Value_Closure *)_freeingFunction;
  return (Value *)retVal;
}

/* Concurrency primitives live in concurrency.c under the refc_* naming
 * scheme used by libs/base/System/Concurrency.idr.  A dead duplicate set
 * of System_Concurrency_Raw_prim__* functions used to live here; it was
 * never referenced by any .idr file and has been removed. */

char const idris2_constr_Int[] = "Int";
char const idris2_constr_Int8[] = "Int8";
char const idris2_constr_Int16[] = "Int16";
char const idris2_constr_Int32[] = "Int32";
char const idris2_constr_Int64[] = "Int64";
char const idris2_constr_Bits8[] = "Bits8";
char const idris2_constr_Bits16[] = "Bits16";
char const idris2_constr_Bits32[] = "Bits32";
char const idris2_constr_Bits64[] = "Bits64";
char const idris2_constr_Double[] = "Double";
char const idris2_constr_Integer[] = "Integer";
char const idris2_constr_Char[] = "Char";
char const idris2_constr_String[] = "String";
char const idris2_constr____gt[] = "->";

#pragma GCC diagnostic pop
