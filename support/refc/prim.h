#pragma once

#include "cBackend.h"

// IORef
//
// readIORef / arrayGet were previously expanded inline as macros that did
// `idris2_newReference(((Value_IORef *)ioref)->v)` — a non-atomic
// load-then-increment.  A concurrent writeIORef could replace `->v` and
// call removeReference on the old pointer between the load and the
// increment, freeing the value out from under the reader.  Both are now
// real functions in prim.c that do an atomic_load on the (now _Atomic)
// slot under idris2_cc_lock(), so the load and refcount bump happen
// atomically with respect to writers and the cycle collector.

Value *idris2_Data_IORef_prim__newIORef(Value *, Value *, Value *);
Value *idris2_Data_IORef_prim__readIORef(Value *, Value *, Value *);
Value *idris2_Data_IORef_prim__writeIORef(Value *, Value *, Value *, Value *);

// Sys

extern Value_String const idris2_predefined_osstring;
extern Value_String const idris2_predefined_codegenstring;
#define idris2_System_Info_prim__os() ((Value *)&idris2_predefined_osstring)
#define idris2_System_Info_prim__codegen()                                     \
  ((Value *)&idris2_predefined_codegenstring)
Value *idris2_crash(Value *msg);

/* Compare a Value_Integer against a decimal-string literal.
 * Returns 1 if equal, 0 otherwise.
 * Used by AConstCase bignum pattern matching to avoid int64 truncation:
 * previously idris2_extractInt truncated any Integer > INT64_MAX silently. */
int idris2_integer_eq_literal(Value *v, const char *lit);

// Array

Value *idris2_Data_IOArray_Prims_prim__newArray(Value *, Value *, Value *,
                                                Value *);
Value *idris2_Data_IOArray_Prims_prim__arrayGet(Value *, Value *, Value *,
                                                Value *);
Value *idris2_Data_IOArray_Prims_prim__arraySet(Value *, Value *, Value *,
                                                Value *, Value *);

// Pointer
Value *idris2_Prelude_IO_prim__onCollect(Value *, Value *, Value *, Value *);
Value *idris2_Prelude_IO_prim__onCollectAny(Value *, Value *, Value *);

/* Concurrency primitives live in concurrency.h under the refc_* naming
 * used by libs/base/System/Concurrency.idr — no declarations here. */

extern char const idris2_constr_Int[];
extern char const idris2_constr_Int8[];
extern char const idris2_constr_Int16[];
extern char const idris2_constr_Int32[];
extern char const idris2_constr_Int64[];
extern char const idris2_constr_Bits8[];
extern char const idris2_constr_Bits16[];
extern char const idris2_constr_Bits32[];
extern char const idris2_constr_Bits64[];
extern char const idris2_constr_Double[];
extern char const idris2_constr_Integer[];
extern char const idris2_constr_Char[];
extern char const idris2_constr_String[];
extern char const idris2_constr____gt[];
