#pragma once

#include "cBackend.h"
#ifndef IDRIS2_NO_GMP
#include <gmp.h>
#endif
#include <math.h>

/* Helper: compare two Value_Integer values.
 * Returns negative / zero / positive like memcmp / strcmp. */
#ifndef IDRIS2_NO_GMP
/* idris2_cmp_Integer is defined as a function in mathFunctions.c to avoid
 * macro-expansion conflicts with GMP's mpz_cmp definition. */
int idris2_cmp_Integer(Value *l, Value *r);
#else
#define idris2_cmp_Integer(l, r)                                               \
  (((Value_Integer *)(l))->i < ((Value_Integer *)(r))->i   ? -1                \
   : ((Value_Integer *)(l))->i > ((Value_Integer *)(r))->i ? 1                 \
                                                           : 0)
#endif

#define idris2_binop(ty, op, l, r)                                             \
  ((Value *)idris2_mk##ty(idris2_vp_to_##ty(l) op idris2_vp_to_##ty(r)))

/* Machine arithmetic is modular. Use unsigned operands before evaluating
 * the operation, not merely a cast after signed overflow has occurred. */
static inline int64_t idris2_signed_bits(uint64_t bits, unsigned width) {
  uint64_t mask = UINT64_MAX >> (64 - width);
  bits &= mask;
  return bits <= (mask >> 1) ? (int64_t)bits
                            : -1 - (int64_t)(mask - bits);
}

#define idris2_wrapping_binop(ty, width, op, l, r) \
  (idris2_mk##ty(idris2_signed_bits( \
      (uint64_t)idris2_vp_to_##ty(l) op (uint64_t)idris2_vp_to_##ty(r), width)))

/* add */
#define idris2_add_Bits8(l, r) (idris2_binop(Bits8, +, l, r))
#define idris2_add_Bits16(l, r) (idris2_binop(Bits16, +, l, r))
#define idris2_add_Bits32(l, r) (idris2_binop(Bits32, +, l, r))
#define idris2_add_Bits64(l, r) (idris2_binop(Bits64, +, l, r))
#define idris2_add_Int8(l, r) (idris2_wrapping_binop(Int8, 8, +, l, r))
#define idris2_add_Int16(l, r) (idris2_wrapping_binop(Int16, 16, +, l, r))
#define idris2_add_Int32(l, r) (idris2_wrapping_binop(Int32, 32, +, l, r))
#define idris2_add_Int64(l, r) (idris2_wrapping_binop(Int64, 64, +, l, r))
Value *idris2_add_Integer(Value *x, Value *y);
#define idris2_add_Double(l, r) (idris2_binop(Double, +, l, r))

/* sub */
#define idris2_sub_Bits8(l, r) (idris2_binop(Bits8, -, l, r))
#define idris2_sub_Bits16(l, r) (idris2_binop(Bits16, -, l, r))
#define idris2_sub_Bits32(l, r) (idris2_binop(Bits32, -, l, r))
#define idris2_sub_Bits64(l, r) (idris2_binop(Bits64, -, l, r))
#define idris2_sub_Int8(l, r) (idris2_wrapping_binop(Int8, 8, -, l, r))
#define idris2_sub_Int16(l, r) (idris2_wrapping_binop(Int16, 16, -, l, r))
#define idris2_sub_Int32(l, r) (idris2_wrapping_binop(Int32, 32, -, l, r))
#define idris2_sub_Int64(l, r) (idris2_wrapping_binop(Int64, 64, -, l, r))
Value *idris2_sub_Integer(Value *x, Value *y);
#define idris2_sub_Double(l, r) (idris2_binop(Double, -, l, r))

/* negate */
#define idris2_negate_Int8(x) \
  (idris2_mkInt8(idris2_signed_bits(UINT64_C(0) - (uint64_t)idris2_vp_to_Int8(x), 8)))
#define idris2_negate_Int16(x) \
  (idris2_mkInt16(idris2_signed_bits(UINT64_C(0) - (uint64_t)idris2_vp_to_Int16(x), 16)))
#define idris2_negate_Int32(x) \
  (idris2_mkInt32(idris2_signed_bits(UINT64_C(0) - (uint64_t)idris2_vp_to_Int32(x), 32)))
#define idris2_negate_Int64(x) \
  (idris2_mkInt64(idris2_signed_bits(UINT64_C(0) - (uint64_t)idris2_vp_to_Int64(x), 64)))
Value *idris2_negate_Integer(Value *x);
#define idris2_negate_Double(x)                                                \
  ((Value *)idris2_mkDouble(-(idris2_vp_to_Double(x))))

/* mul */
#define idris2_mul_Bits8(l, r) (idris2_binop(Bits8, *, l, r))
#define idris2_mul_Bits16(l, r) \
  (idris2_mkBits16((uint32_t)idris2_vp_to_Bits16(l) * (uint32_t)idris2_vp_to_Bits16(r)))
#define idris2_mul_Bits32(l, r) (idris2_binop(Bits32, *, l, r))
#define idris2_mul_Bits64(l, r) (idris2_binop(Bits64, *, l, r))
#define idris2_mul_Int8(l, r) (idris2_wrapping_binop(Int8, 8, *, l, r))
#define idris2_mul_Int16(l, r) (idris2_wrapping_binop(Int16, 16, *, l, r))
#define idris2_mul_Int32(l, r) (idris2_wrapping_binop(Int32, 32, *, l, r))
#define idris2_mul_Int64(l, r) (idris2_wrapping_binop(Int64, 64, *, l, r))
Value *idris2_mul_Integer(Value *x, Value *y);
#define idris2_mul_Double(l, r) (idris2_binop(Double, *, l, r))

/* div */
#define idris2_div_Bits8(l, r) (idris2_binop(Bits8, /, l, r))
#define idris2_div_Bits16(l, r) (idris2_binop(Bits16, /, l, r))
#define idris2_div_Bits32(l, r) (idris2_binop(Bits32, /, l, r))
#define idris2_div_Bits64(l, r) (idris2_binop(Bits64, /, l, r))
Value *idris2_div_Int8(Value *x, Value *y);
Value *idris2_div_Int16(Value *x, Value *y);
Value *idris2_div_Int32(Value *x, Value *y);
Value *idris2_div_Int64(Value *x, Value *y);
Value *idris2_div_Integer(Value *x, Value *y);
#define idris2_div_Double(l, r) (idris2_binop(Double, /, l, r))

/* mod */
#define idris2_mod_Bits8(l, r) (idris2_binop(Bits8, %, l, r))
#define idris2_mod_Bits16(l, r) (idris2_binop(Bits16, %, l, r))
#define idris2_mod_Bits32(l, r) (idris2_binop(Bits32, %, l, r))
#define idris2_mod_Bits64(l, r) (idris2_binop(Bits64, %, l, r))
Value *idris2_mod_Int8(Value *x, Value *y);
Value *idris2_mod_Int16(Value *x, Value *y);
Value *idris2_mod_Int32(Value *x, Value *y);
Value *idris2_mod_Int64(Value *x, Value *y);
Value *idris2_mod_Integer(Value *x, Value *y);

/* Euclidean div/mod on signed values, identical to idris2_div_Int64 and
 * idris2_mod_Int64 but without boxing. Used by scalar workers emitted by the
 * compiler. Narrower Int types widen to int64_t and truncate the result. */
static inline int64_t idris2_scalar_mod_i64(int64_t n, int64_t d) {
  if (d == 0) IDRIS2_ABORT();
  if (d == -1) return 0; /* avoids INT64_MIN % -1 */
  int64_t r = n % d;
  if (r < 0) r = (int64_t)((uint64_t)r + (d < 0 ? -(uint64_t)d : (uint64_t)d));
  return r;
}
static inline int64_t idris2_scalar_div_i64(int64_t n, int64_t d) {
  if (d == 0) IDRIS2_ABORT();
  if (d == -1) return (int64_t)(0 - (uint64_t)n);
  int64_t q = n / d;
  if (n % d < 0) q += (d > 0) ? -1 : 1;
  return q;
}

/* Unsigned left shift avoids signed-negative/overflow UB. */
static inline uint64_t idris2_shift_left_bits(uint64_t bits, uint64_t count) {
  return count < 64 ? bits << count : UINT64_C(0);
}

/* shiftl */
#define idris2_shiftl_Bits8(l, r) \
  (idris2_mkBits8(idris2_shift_left_bits((uint64_t)idris2_vp_to_Bits8(l), (uint64_t)idris2_vp_to_Bits8(r))))
#define idris2_shiftl_Bits16(l, r) \
  (idris2_mkBits16(idris2_shift_left_bits((uint64_t)idris2_vp_to_Bits16(l), (uint64_t)idris2_vp_to_Bits16(r))))
#define idris2_shiftl_Bits32(l, r) \
  (idris2_mkBits32(idris2_shift_left_bits((uint64_t)idris2_vp_to_Bits32(l), (uint64_t)idris2_vp_to_Bits32(r))))
#define idris2_shiftl_Bits64(l, r) \
  (idris2_mkBits64(idris2_shift_left_bits((uint64_t)idris2_vp_to_Bits64(l), (uint64_t)idris2_vp_to_Bits64(r))))
#define idris2_shiftl_Int8(l, r) \
  (idris2_mkInt8(idris2_signed_bits(idris2_shift_left_bits((uint64_t)idris2_vp_to_Int8(l), (uint64_t)idris2_vp_to_Int8(r)), 8)))
#define idris2_shiftl_Int16(l, r) \
  (idris2_mkInt16(idris2_signed_bits(idris2_shift_left_bits((uint64_t)idris2_vp_to_Int16(l), (uint64_t)idris2_vp_to_Int16(r)), 16)))
#define idris2_shiftl_Int32(l, r) \
  (idris2_mkInt32(idris2_signed_bits(idris2_shift_left_bits((uint64_t)idris2_vp_to_Int32(l), (uint64_t)idris2_vp_to_Int32(r)), 32)))
#define idris2_shiftl_Int64(l, r) \
  (idris2_mkInt64(idris2_signed_bits(idris2_shift_left_bits((uint64_t)idris2_vp_to_Int64(l), (uint64_t)idris2_vp_to_Int64(r)), 64)))
Value *idris2_shiftl_Integer(Value *x, Value *y);

/* shiftr */
#define idris2_shiftr_Bits8(l, r) (idris2_binop(Bits8, >>, l, r))
#define idris2_shiftr_Bits16(l, r) (idris2_binop(Bits16, >>, l, r))
#define idris2_shiftr_Bits32(l, r) (idris2_binop(Bits32, >>, l, r))
#define idris2_shiftr_Bits64(l, r) (idris2_binop(Bits64, >>, l, r))
#define idris2_shiftr_Int8(l, r) (idris2_binop(Int8, >>, l, r))
#define idris2_shiftr_Int16(l, r) (idris2_binop(Int16, >>, l, r))
#define idris2_shiftr_Int32(l, r) (idris2_binop(Int32, >>, l, r))
#define idris2_shiftr_Int64(l, r) (idris2_binop(Int64, >>, l, r))
Value *idris2_shiftr_Integer(Value *x, Value *y);

/* and */
#define idris2_and_Bits8(l, r) (idris2_binop(Bits8, &, l, r))
#define idris2_and_Bits16(l, r) (idris2_binop(Bits16, &, l, r))
#define idris2_and_Bits32(l, r) (idris2_binop(Bits32, &, l, r))
#define idris2_and_Bits64(l, r) (idris2_binop(Bits64, &, l, r))
#define idris2_and_Int8(l, r) (idris2_binop(Int8, &, l, r))
#define idris2_and_Int16(l, r) (idris2_binop(Int16, &, l, r))
#define idris2_and_Int32(l, r) (idris2_binop(Int32, &, l, r))
#define idris2_and_Int64(l, r) (idris2_binop(Int64, &, l, r))
Value *idris2_and_Integer(Value *x, Value *y);

/* or */
#define idris2_or_Bits8(l, r) (idris2_binop(Bits8, |, l, r))
#define idris2_or_Bits16(l, r) (idris2_binop(Bits16, |, l, r))
#define idris2_or_Bits32(l, r) (idris2_binop(Bits32, |, l, r))
#define idris2_or_Bits64(l, r) (idris2_binop(Bits64, |, l, r))
#define idris2_or_Int8(l, r) (idris2_binop(Int8, |, l, r))
#define idris2_or_Int16(l, r) (idris2_binop(Int16, |, l, r))
#define idris2_or_Int32(l, r) (idris2_binop(Int32, |, l, r))
#define idris2_or_Int64(l, r) (idris2_binop(Int64, |, l, r))
Value *idris2_or_Integer(Value *x, Value *y);

/* xor */
#define idris2_xor_Bits8(l, r) (idris2_binop(Bits8, ^, l, r))
#define idris2_xor_Bits16(l, r) (idris2_binop(Bits16, ^, l, r))
#define idris2_xor_Bits32(l, r) (idris2_binop(Bits32, ^, l, r))
#define idris2_xor_Bits64(l, r) (idris2_binop(Bits64, ^, l, r))
#define idris2_xor_Int8(l, r) (idris2_binop(Int8, ^, l, r))
#define idris2_xor_Int16(l, r) (idris2_binop(Int16, ^, l, r))
#define idris2_xor_Int32(l, r) (idris2_binop(Int32, ^, l, r))
#define idris2_xor_Int64(l, r) (idris2_binop(Int64, ^, l, r))
Value *idris2_xor_Integer(Value *x, Value *y);

#define idris2_cmpop(ty, op, l, r)                                             \
  (idris2_mkBool((idris2_vp_to_##ty(l) op idris2_vp_to_##ty(r)) ? 1 : 0))

/* lt */
#define idris2_lt_Bits8(l, r) (idris2_cmpop(Bits8, <, l, r))
#define idris2_lt_Bits16(l, r) (idris2_cmpop(Bits16, <, l, r))
#define idris2_lt_Bits32(l, r) (idris2_cmpop(Bits32, <, l, r))
#define idris2_lt_Bits64(l, r) (idris2_cmpop(Bits64, <, l, r))
#define idris2_lt_Int8(l, r) (idris2_cmpop(Int8, <, l, r))
#define idris2_lt_Int16(l, r) (idris2_cmpop(Int16, <, l, r))
#define idris2_lt_Int32(l, r) (idris2_cmpop(Int32, <, l, r))
#define idris2_lt_Int64(l, r) (idris2_cmpop(Int64, <, l, r))
#define idris2_lt_Integer(l, r) (idris2_mkBool(idris2_cmp_Integer(l, r) < 0))
#define idris2_lt_Double(l, r) (idris2_cmpop(Double, <, l, r))
#define idris2_lt_Char(l, r) (idris2_cmpop(Char, <, l, r))
#define idris2_lt_String(l, r)                                                 \
  (idris2_mkBool(                                                              \
      strcmp(((Value_String *)(l))->str, ((Value_String *)(r))->str) < 0))

/* gt */
#define idris2_gt_Bits8(l, r) (idris2_cmpop(Bits8, >, l, r))
#define idris2_gt_Bits16(l, r) (idris2_cmpop(Bits16, >, l, r))
#define idris2_gt_Bits32(l, r) (idris2_cmpop(Bits32, >, l, r))
#define idris2_gt_Bits64(l, r) (idris2_cmpop(Bits64, >, l, r))
#define idris2_gt_Int8(l, r) (idris2_cmpop(Int8, >, l, r))
#define idris2_gt_Int16(l, r) (idris2_cmpop(Int16, >, l, r))
#define idris2_gt_Int32(l, r) (idris2_cmpop(Int32, >, l, r))
#define idris2_gt_Int64(l, r) (idris2_cmpop(Int64, >, l, r))
#define idris2_gt_Integer(l, r) (idris2_mkBool(idris2_cmp_Integer(l, r) > 0))
#define idris2_gt_Double(l, r) (idris2_cmpop(Double, >, l, r))
#define idris2_gt_Char(l, r) (idris2_cmpop(Char, >, l, r))
#define idris2_gt_String(l, r)                                                 \
  (idris2_mkBool(                                                              \
      strcmp(((Value_String *)(l))->str, ((Value_String *)(r))->str) > 0))

/* eq */
#define idris2_eq_Bits8(l, r) (idris2_cmpop(Bits8, ==, l, r))
#define idris2_eq_Bits16(l, r) (idris2_cmpop(Bits16, ==, l, r))
#define idris2_eq_Bits32(l, r) (idris2_cmpop(Bits32, ==, l, r))
#define idris2_eq_Bits64(l, r) (idris2_cmpop(Bits64, ==, l, r))
#define idris2_eq_Int8(l, r) (idris2_cmpop(Int8, ==, l, r))
#define idris2_eq_Int16(l, r) (idris2_cmpop(Int16, ==, l, r))
#define idris2_eq_Int32(l, r) (idris2_cmpop(Int32, ==, l, r))
#define idris2_eq_Int64(l, r) (idris2_cmpop(Int64, ==, l, r))
#define idris2_eq_Integer(l, r) (idris2_mkBool(idris2_cmp_Integer(l, r) == 0))
#define idris2_eq_Double(l, r) (idris2_cmpop(Double, ==, l, r))
#define idris2_eq_Char(l, r) (idris2_cmpop(Char, ==, l, r))
#define idris2_eq_String(l, r)                                                 \
  (idris2_mkBool(                                                              \
      strcmp(((Value_String *)(l))->str, ((Value_String *)(r))->str) == 0))

/* lte */
#define idris2_lte_Bits8(l, r) (idris2_cmpop(Bits8, <=, l, r))
#define idris2_lte_Bits16(l, r) (idris2_cmpop(Bits16, <=, l, r))
#define idris2_lte_Bits32(l, r) (idris2_cmpop(Bits32, <=, l, r))
#define idris2_lte_Bits64(l, r) (idris2_cmpop(Bits64, <=, l, r))
#define idris2_lte_Int8(l, r) (idris2_cmpop(Int8, <=, l, r))
#define idris2_lte_Int16(l, r) (idris2_cmpop(Int16, <=, l, r))
#define idris2_lte_Int32(l, r) (idris2_cmpop(Int32, <=, l, r))
#define idris2_lte_Int64(l, r) (idris2_cmpop(Int64, <=, l, r))
#define idris2_lte_Integer(l, r) (idris2_mkBool(idris2_cmp_Integer(l, r) <= 0))
#define idris2_lte_Double(l, r) (idris2_cmpop(Double, <=, l, r))
#define idris2_lte_Char(l, r) (idris2_cmpop(Char, <=, l, r))
#define idris2_lte_String(l, r)                                                \
  (idris2_mkBool(                                                              \
      strcmp(((Value_String *)(l))->str, ((Value_String *)(r))->str) <= 0))

/* gte */
#define idris2_gte_Bits8(l, r) (idris2_cmpop(Bits8, >=, l, r))
#define idris2_gte_Bits16(l, r) (idris2_cmpop(Bits16, >=, l, r))
#define idris2_gte_Bits32(l, r) (idris2_cmpop(Bits32, >=, l, r))
#define idris2_gte_Bits64(l, r) (idris2_cmpop(Bits64, >=, l, r))
#define idris2_gte_Int8(l, r) (idris2_cmpop(Int8, >=, l, r))
#define idris2_gte_Int16(l, r) (idris2_cmpop(Int16, >=, l, r))
#define idris2_gte_Int32(l, r) (idris2_cmpop(Int32, >=, l, r))
#define idris2_gte_Int64(l, r) (idris2_cmpop(Int64, >=, l, r))
#define idris2_gte_Integer(l, r) (idris2_mkBool(idris2_cmp_Integer(l, r) >= 0))
#define idris2_gte_Double(l, r) (idris2_cmpop(Double, >=, l, r))
#define idris2_gte_Char(l, r) (idris2_cmpop(Char, >=, l, r))
#define idris2_gte_String(l, r)                                                \
  (idris2_mkBool(                                                              \
      strcmp(((Value_String *)(l))->str, ((Value_String *)(r))->str) >= 0))
