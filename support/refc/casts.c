#include "casts.h"
#include "utf8.h"

#include <errno.h>
#include <inttypes.h>
#include <math.h>

Value *idris2_cast_String_to_Char_impl(Value *s) {
  const char *str = ((Value_String *)s)->str;
  /* Empty-string guard: utf8_decode on an empty buffer reads past the
   * '\0' terminator and produces an indeterminate codepoint.  Return
   * '\0' so that cast "" to Char is well-defined rather than UB.
   * The Idris-level cast is partial; this is a runtime safety net. */
  if (str == NULL || str[0] == '\0')
    return idris2_mkChar(0);
  uint32_t cp;
  utf8_decode(str, &cp);
  return idris2_mkChar(cp);
}

/*  conversions from Int8  */
Value *idris2_cast_Int8_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Int8(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Int8(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Int8_to_String(Value *input) {
  int8_t x = idris2_vp_to_Int8(input);

  int l = snprintf(NULL, 0, "%" PRId8 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRId8 "", x);

  return (Value *)retVal;
}

/*  conversions from Int16  */
Value *idris2_cast_Int16_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Int16(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Int16(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Int16_to_String(Value *input) {
  int16_t x = idris2_vp_to_Int16(input);

  int l = snprintf(NULL, 0, "%" PRId16 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRId16 "", x);

  return (Value *)retVal;
}

/*  conversions from Int32  */
Value *idris2_cast_Int32_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Int32(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Int32(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Int32_to_String(Value *input) {
  int32_t x = idris2_vp_to_Int32(input);

  int l = snprintf(NULL, 0, "%" PRId32 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRId32 "", x);

  return (Value *)retVal;
}

/*  conversions from Int64  */
Value *idris2_cast_Int64_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Int64(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = idris2_vp_to_Int64(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Int64_to_String(Value *input) {
  int64_t from = idris2_vp_to_Int64(input);
  int l = snprintf(NULL, 0, "%" PRId64 "", from);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRId64 "", from);

  return (Value *)retVal;
}

Value *idris2_cast_Double_to_Integer(Value *input) {
  double d = idris2_vp_to_Double(input);
  /* mpz_set_d / (int64_t)cast are undefined for NaN and +/-Inf.
   * Clamp non-finite inputs to 0 so the cast is total rather than UB. */
  if (!isfinite(d))
    d = 0.0;
#ifndef IDRIS2_NO_GMP
  Value_Integer *retVal = idris2_mkInteger();
  mpz_set_d(IDRIS2_INT_MPZ(retVal), d);
  return (Value *)retVal;
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)d;
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Double_to_String(Value *input) {
  double x = idris2_vp_to_Double(input);

  int l = snprintf(NULL, 0, "%f", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%f", x);

  return (Value *)retVal;
}

Value *idris2_cast_Char_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Char(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Char(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Char_to_String(Value *input) {
  Value_String *retVal = idris2_mkEmptyString(2);
  retVal->str[0] = idris2_vp_to_Char(input);

  return (Value *)retVal;
}

/* Narrow integer casts wrap modulo 2^width, matching Idris primitive
 * casts. Unsigned accumulation remains defined even for very long strings.
 * Keep the existing 64-bit conversion policy separate. */
static uint32_t idris2_parse_narrow_bits(const char *s) {
  while (*s == ' ' || *s == '\t' || *s == '\n' ||
         *s == '\r' || *s == '\f' || *s == '\v')
    s++;
  int negative = *s == '-';
  if (*s == '-' || *s == '+')
    s++;
  uint32_t value = 0;
  while (*s >= '0' && *s <= '9')
    value = value * UINT32_C(10) + (uint32_t)(*s++ - '0');
  return negative ? UINT32_C(0) - value : value;
}

static int64_t idris2_parse_narrow_signed(const char *s, unsigned width) {
  uint32_t mask = UINT32_MAX >> (32 - width);
  uint32_t value = idris2_parse_narrow_bits(s) & mask;
  return value <= (mask >> 1) ? (int64_t)value
                             : -1 - (int64_t)(mask - value);
}

static uint64_t idris2_parse_unsigned_clamped(const char *s, uint64_t hi) {
  char *end;
  errno = 0;
  /* Reject a leading '-': strtoull silently wraps negatives, which would
   * turn e.g. "-1" into UINT64_MAX. */
  while (*s == ' ' || *s == '\t')
    s++;
  if (*s == '-')
    return 0;
  unsigned long long v = strtoull(s, &end, 10);
  if (end == s)
    return 0;
  if (errno == ERANGE || v > hi)
    return hi;
  return (uint64_t)v;
}

Value *idris2_cast_String_to_Bits8(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkBits8(
      (uint8_t)idris2_parse_narrow_bits(from->str));
}

Value *idris2_cast_String_to_Bits16(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkBits16(
      (uint16_t)idris2_parse_narrow_bits(from->str));
}

Value *idris2_cast_String_to_Bits32(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkBits32(
      (uint32_t)idris2_parse_narrow_bits(from->str));
}

Value *idris2_cast_String_to_Bits64(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkBits64(
      idris2_parse_unsigned_clamped(from->str, UINT64_MAX));
}

Value *idris2_cast_String_to_Int8(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkInt8(
      (int8_t)idris2_parse_narrow_signed(from->str, 8));
}

Value *idris2_cast_String_to_Int16(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkInt16(
      (int16_t)idris2_parse_narrow_signed(from->str, 16));
}

Value *idris2_cast_String_to_Int32(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkInt32(
      (int32_t)idris2_parse_narrow_signed(from->str, 32));
}

Value *idris2_cast_String_to_Int64(Value *input) {
  Value_String *from = (Value_String *)input;
  return (Value *)idris2_mkInt64((int64_t)strtoll(from->str, NULL, 10));
}

Value *idris2_cast_String_to_Integer(Value *input) {
  Value_String *from = (Value_String *)input;
#ifndef IDRIS2_NO_GMP
  Value_Integer *retVal = idris2_mkInteger();
  mpz_set_str(IDRIS2_INT_MPZ(retVal), from->str, 10);
  return (Value *)retVal;
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)strtoll(from->str, NULL, 10);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_String_to_Double(Value *input) {
  return (Value *)idris2_mkDouble(atof(((Value_String *)input)->str));
}

/*  conversions from Bits8  */
Value *idris2_cast_Bits8_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Bits8(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Bits8(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Bits8_to_String(Value *input) {
  uint8_t x = idris2_vp_to_Bits8(input);

  int l = snprintf(NULL, 0, "%" PRIu8 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRIu8 "", x);

  return (Value *)retVal;
}

/*  conversions from Bits16  */
Value *idris2_cast_Bits16_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Bits16(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Bits16(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Bits16_to_String(Value *input) {
  uint16_t x = idris2_vp_to_Bits16(input);

  int l = snprintf(NULL, 0, "%" PRIu16 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRIu16 "", x);

  return (Value *)retVal;
}

/*  conversions from Bits32  */
Value *idris2_cast_Bits32_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  return idris2_mkIntegerFast((int64_t)idris2_vp_to_Bits32(input));
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Bits32(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Bits32_to_String(Value *input) {
  uint32_t x = idris2_vp_to_Bits32(input);

  int l = snprintf(NULL, 0, "%" PRIu32 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRIu32 "", x);

  return (Value *)retVal;
}

/*  conversions from Bits64  */
Value *idris2_cast_Bits64_to_Integer(Value *input) {
#ifndef IDRIS2_NO_GMP
  uint64_t v = idris2_vp_to_Bits64(input);
  if (v <= (uint64_t)INT64_MAX)
    return idris2_mkIntegerFast((int64_t)v);
  Value_Integer *retVal = idris2_mkInteger();
  mpz_set_ui(IDRIS2_INT_MPZ(retVal), (unsigned long)(v >> 32));
  mpz_mul_2exp(IDRIS2_INT_MPZ(retVal), IDRIS2_INT_MPZ(retVal), 32);
  mpz_add_ui(IDRIS2_INT_MPZ(retVal), IDRIS2_INT_MPZ(retVal),
             (unsigned long)(v & 0xFFFFFFFFULL));
  return (Value *)retVal;
#else
  Value_Integer *retVal = idris2_mkInteger();
  retVal->i = (int64_t)idris2_vp_to_Bits64(input);
  return (Value *)retVal;
#endif
}

Value *idris2_cast_Bits64_to_String(Value *input) {
  uint64_t x = idris2_vp_to_Bits64(input);

  int l = snprintf(NULL, 0, "%" PRIu64 "", x);
  Value_String *retVal = idris2_mkEmptyString(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRIu64 "", x);

  return (Value *)retVal;
}

/*  conversions from Integer */
#ifndef IDRIS2_NO_GMP
static uint64_t mpz_get_lsb(mpz_t i, mp_bitcnt_t b) {
  mpz_t r;
  mpz_init(r);
  mpz_fdiv_r_2exp(r, i, b);
  uint64_t retVal = mpz_get_ui(r);
  mpz_clear(r);
  return retVal;
}

/* Variant that handles small-integer fast path. */
static uint64_t integer_get_lsb(Value_Integer *from, mp_bitcnt_t b) {
  if (IDRIS2_INT_IS_SMALL(from)) {
    uint64_t v = (uint64_t)IDRIS2_INT_FAST(from);
    return (b >= 64) ? v : (v & ((1ULL << b) - 1));
  }
  return mpz_get_lsb(IDRIS2_INT_MPZ(from), b);
}
#else
static uint64_t int64_get_lsb(int64_t i, unsigned b) {
  if (b >= 64)
    return (uint64_t)i;
  return (uint64_t)i & ((1ULL << b) - 1);
}
#endif

Value *idris2_cast_Integer_to_Bits8(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkBits8((uint8_t)integer_get_lsb(from, 8));
#else
  return (Value *)idris2_mkBits8((uint8_t)int64_get_lsb(from->i, 8));
#endif
}

Value *idris2_cast_Integer_to_Bits16(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkBits16((uint16_t)integer_get_lsb(from, 16));
#else
  return (Value *)idris2_mkBits16((uint16_t)int64_get_lsb(from->i, 16));
#endif
}

Value *idris2_cast_Integer_to_Bits32(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkBits32((uint32_t)integer_get_lsb(from, 32));
#else
  return (Value *)idris2_mkBits32((uint32_t)int64_get_lsb(from->i, 32));
#endif
}

Value *idris2_cast_Integer_to_Bits64(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkBits64((uint64_t)integer_get_lsb(from, 64));
#else
  return (Value *)idris2_mkBits64((uint64_t)from->i);
#endif
}

Value *idris2_cast_Integer_to_Int8(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkInt8((int8_t)integer_get_lsb(from, 8));
#else
  return (Value *)idris2_mkInt8((int8_t)from->i);
#endif
}

Value *idris2_cast_Integer_to_Int16(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkInt16((int16_t)integer_get_lsb(from, 16));
#else
  return (Value *)idris2_mkInt16((int16_t)from->i);
#endif
}

Value *idris2_cast_Integer_to_Int32(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkInt32((int32_t)integer_get_lsb(from, 32));
#else
  return (Value *)idris2_mkInt32((int32_t)from->i);
#endif
}

Value *idris2_cast_Integer_to_Int64(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  return (Value *)idris2_mkInt64((int64_t)integer_get_lsb(from, 64));
#else
  return (Value *)idris2_mkInt64(from->i);
#endif
}

Value *idris2_cast_Integer_to_Double(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
#ifndef IDRIS2_NO_GMP
  if (IDRIS2_INT_IS_SMALL(from))
    return (Value *)idris2_mkDouble((double)IDRIS2_INT_FAST(from));
  return (Value *)idris2_mkDouble(mpz_get_d(IDRIS2_INT_MPZ(from)));
#else
  return (Value *)idris2_mkDouble((double)from->i);
#endif
}

Value *idris2_cast_Integer_to_Char(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
  uint32_t cp;
#ifndef IDRIS2_NO_GMP
  if (IDRIS2_INT_IS_SMALL(from)) {
    int64_t v = IDRIS2_INT_FAST(from);
    cp = (v < 0) ? UINT32_MAX : (uint32_t)v;
  } else if (mpz_sgn(IDRIS2_INT_MPZ(from)) < 0) {
    cp = UINT32_MAX; /* will fail validCodePoint check → '\0' */
  } else {
    cp = (uint32_t)mpz_get_ui(IDRIS2_INT_MPZ(from));
  }
#else
  if (from->i < 0) {
    cp = UINT32_MAX;
  } else {
    cp = (uint32_t)from->i;
  }
#endif
  return (Value *)idris2_mkChar(idris2_validCodePoint(cp));
}

Value *idris2_cast_Integer_to_String(Value *input) {
  Value_Integer *from = (Value_Integer *)input;
  Value_String *retVal = IDRIS2_NEW_VALUE(Value_String);
  retVal->header.tag = STRING_TAG;
#ifndef IDRIS2_NO_GMP
  if (IDRIS2_INT_IS_SMALL(from)) {
    int64_t v = IDRIS2_INT_FAST(from);
    int l = snprintf(NULL, 0, "%" PRId64 "", v);
    retVal->str = (char *)malloc(l + 1);
    snprintf(retVal->str, (size_t)l + 1, "%" PRId64 "", v);
  } else {
    retVal->str = mpz_get_str(NULL, 10, IDRIS2_INT_MPZ(from));
  }
#else
  int l = snprintf(NULL, 0, "%" PRId64 "", from->i);
  retVal->str = (char *)malloc(l + 1);
  snprintf(retVal->str, (size_t)l + 1, "%" PRId64 "", from->i);
#endif
  return (Value *)retVal;
}
