#include "prim.h"
#include "idris2_config.h"
#include "refc_util.h"
#include <errno.h>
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
  ioRef->v = idris2_newReference(input_value);
  return (Value *)ioRef;
}

Value *idris2_Data_IORef_prim__writeIORef(Value *IDRIS2_UNUSED erased,
                                          Value *_ioref, Value *new_value,
                                          Value *IDRIS2_UNUSED _world) {
  Value_IORef *ioref = (Value_IORef *)_ioref;
  idris2_newReference(new_value);
  Value *old = ioref->v;
  ioref->v = new_value;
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
  Value_Array *a = idris2_makeArray(length);

  for (int i = 0; i < length; i++) {
    a->arr[i] = idris2_newReference(v);
  }

  return (Value *)a;
}

Value *idris2_Data_IOArray_Prims_prim__arraySet(Value *IDRIS2_UNUSED erased,
                                                Value *_array, Value *index,
                                                Value *v,
                                                Value *IDRIS2_UNUSED _word) {
  Value_Array *a = (Value_Array *)_array;
  idris2_removeReference(a->arr[idris2_vp_to_Int64(index)]);
  a->arr[idris2_vp_to_Int64(index)] = idris2_newReference(v);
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
  retVal->p = (Value_Pointer *)idris2_newReference(_anyPtr);
  retVal->onCollectFct = (Value_Closure *)_freeingFunction;
  return (Value *)retVal;
}

Value *idris2_Prelude_IO_prim__onCollectAny(Value *_anyPtr,
                                            Value *_freeingFunction,
                                            Value *IDRIS2_UNUSED _world) {
  Value_GCPointer *retVal = IDRIS2_NEW_VALUE(Value_GCPointer);
  retVal->header.tag = GC_POINTER_TAG;
  retVal->p = (Value_Pointer *)idris2_newReference(_anyPtr);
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
