#pragma once

#include "cBackend.h"
#include "safepoint.h"

void idris2_missing_ffi(void);

/* Serialize libffi trampoline allocator calls across generated C modules.
 * The lock must be released before invoking a foreign function or callback. */
void idris2_lock_callback_allocator(void);
void idris2_unlock_callback_allocator(void);

#define idris2_isUnique(x) ((x)->header.refCounter == 1)
void idris2_removeReuseConstructor(Value_Constructor *constr);

Value *idris2_apply_closure(Value *, Value *arg);
Value *idris2_apply_closure2(Value *, Value *first, Value *second);
Value *idris2_tailcall_apply_closure(Value *_clos, Value *arg);
Value *idris2_trampoline(Value *closure);

int idris2_extractInt(Value *);
