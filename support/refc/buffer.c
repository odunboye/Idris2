#include "buffer.h"
#include "idris2_config.h"
#include "refc_util.h"
#include "runtime.h"
#include "safepoint.h"
#include <string.h>

void *newBuffer(int bytes) {
  size_t size = sizeof(Buffer) + bytes * sizeof(uint8_t);

  Buffer *buf = (Buffer *)IDRIS2_MALLOC(size);
  if (buf == NULL) {
    return NULL;
  }

  buf->size = bytes;
  memset(buf->data, 0, bytes);

  return (void *)buf;
}

void *idris2_newDenseBits64(int64_t bytes) {
  IDRIS2_REFC_VERIFY(bytes >= 0 && bytes <= INT32_MAX &&
                         (uint64_t)bytes <= SIZE_MAX - sizeof(Buffer),
                     "invalid dense buffer size");
  Buffer *buffer = IDRIS2_MALLOC(sizeof(Buffer) + (size_t)bytes);
  IDRIS2_REFC_VERIFY(buffer != NULL, "dense buffer allocation failed");
  buffer->size = (int)bytes;
  return buffer;
}

uint64_t idris2_getDenseBits64(void *buffer, int64_t offset) {
  const char *data = ((Buffer *)buffer)->data + offset;
  uint64_t value;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  memcpy(&value, data, sizeof(value));
#else
  value = 0;
  for (int i = 0; i < 8; ++i)
    value |= (uint64_t)(uint8_t)data[i] << (8 * i);
#endif
  return value;
}

uint8_t idris2_fixedBufferFits(void *buffer, int64_t offset, int64_t width) {
  const int64_t size = ((Buffer *)buffer)->size;
  return offset >= 0 && offset <= size && width >= 0 && width <= size - offset;
}

void *idris2_decodeFixedTwoWords(void *type, void *buffer, int64_t offset,
                                void *callback, void *fallback) {
  (void)type;
  if (!idris2_fixedBufferFits(buffer, offset, 16))
    return idris2_newReference(fallback);
  const uint64_t first = idris2_getDenseBits64(buffer, offset);
  const uint64_t second = idris2_getDenseBits64(buffer, offset + 8);
  return idris2_apply_closure2(idris2_newReference(callback),
                               idris2_mkBits64(first), idris2_mkBits64(second));
}

/* The generated decoder has already checked the entire span. The sign of
 * width selects byte order. Neither branch assumes aligned storage. */
uint64_t idris2_getFixedBufferField(void *buffer, int64_t offset, int64_t width) {
  if (width == 8)
    return idris2_getDenseBits64(buffer, offset);
  const unsigned char *data = (const unsigned char *)((Buffer *)buffer)->data + offset;
  uint64_t value = 0;
  if (width < 0) {
    for (int64_t i = 0; i < -width; ++i)
      value = (value << 8) | data[i];
  } else {
    for (int64_t i = width; i > 0; --i)
      value = (value << 8) | data[i - 1];
  }
  return value;
}

void idris2_setDenseBits64(void *buffer, int64_t offset, uint64_t value) {
  char *data = ((Buffer *)buffer)->data + offset;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  memcpy(data, &value, sizeof(value));
#else
  for (int i = 0; i < 8; ++i) {
    data[i] = (char)(uint8_t)value;
    value >>= 8;
  }
#endif
}

/* Poll between bounded chunks, keeping the element loops vectorizable. */
enum { DENSE_CHUNK_BYTES = 4096 * 8 };

void *idris2_affineDenseBits64(int64_t bytes, uint64_t seed, uint64_t step) {
  Buffer *buffer = idris2_newDenseBits64(bytes);
  for (int64_t offset = 0; offset < bytes;) {
    idris2_safepoint_poll();
    int64_t end = offset + DENSE_CHUNK_BYTES;
    if (end > bytes)
      end = bytes;
    for (; offset < end; offset += 8) {
      idris2_setDenseBits64(buffer, offset, seed);
      seed += step;
    }
  }
  return buffer;
}

uint64_t idris2_sumDenseBits64(void *buffer, uint64_t initial) {
  const int64_t bytes = ((Buffer *)buffer)->size;
  for (int64_t offset = 0; offset < bytes;) {
    idris2_safepoint_poll();
    int64_t end = offset + DENSE_CHUNK_BYTES;
    if (end > bytes)
      end = bytes;
    for (; offset < end; offset += 8)
      initial += idris2_getDenseBits64(buffer, offset);
  }
  return initial;
}

void *idris2_quadraticDenseBits64(int64_t bytes, uint64_t seed) {
  Buffer *buffer = idris2_newDenseBits64(bytes);
  for (int64_t offset = 0; offset < bytes;) {
    idris2_safepoint_poll();
    int64_t end = offset + DENSE_CHUNK_BYTES;
    if (end > bytes)
      end = bytes;
    for (; offset < end; offset += 8) {
      const uint64_t index = (uint64_t)offset / 8;
      idris2_setDenseBits64(buffer, offset, seed + index * index);
    }
  }
  return buffer;
}

/* The FFI wrapper owns the callback and buffer for the whole call. Each
 * invocation receives its own owned reference under RefC's ordinary ABI. */
void *idris2_generateDenseBits64(int64_t bytes, void *callback) {
  Buffer *buffer = idris2_newDenseBits64(bytes);
  for (int64_t offset = 0; offset < bytes; offset += 8) {
    idris2_safepoint_poll();
    Value *word = idris2_apply_closure(idris2_newReference((Value *)callback),
                                      idris2_mkInt64(offset / 8));
    idris2_setDenseBits64(buffer, offset, idris2_vp_to_Bits64(word));
    idris2_removeReference(word);
  }
  return buffer;
}

uint64_t idris2_foldDenseBits64(void *buffer, void *callback, uint64_t initial) {
  const int64_t bytes = ((Buffer *)buffer)->size;
  Value *acc = idris2_mkBits64(initial);
  for (int64_t offset = 0; offset < bytes; offset += 8) {
    idris2_safepoint_poll();
    Value *word = idris2_mkBits64(idris2_getDenseBits64(buffer, offset));
    acc = idris2_apply_closure2(idris2_newReference((Value *)callback), acc, word);
  }
  const uint64_t result = idris2_vp_to_Bits64(acc);
  idris2_removeReference(acc);
  return result;
}

static void assert_valid_range(Buffer *buf, int64_t offset, int64_t len) {
  IDRIS2_REFC_VERIFY(offset >= 0, "offset (%lld) < 0", (long long)offset);
  IDRIS2_REFC_VERIFY(len >= 0, "len (%lld) < 0", (long long)len);
  IDRIS2_REFC_VERIFY(offset + len <= buf->size,
                     "offset (%lld) + len (%lld) > buf.size (%lld)",
                     (long long)offset, (long long)len, (long long)buf->size);
}

void copyBuffer(void *from, int from_offset, int len, void *to, int to_offset) {
  Buffer *bfrom = from;
  Buffer *bto = to;

  assert_valid_range(bfrom, from_offset, len);
  assert_valid_range(bto, to_offset, len);

  memcpy(bto->data + to_offset, bfrom->data + from_offset, len);
}

int getBufferSize(void *buffer) { return ((Buffer *)buffer)->size; }

void setBufferUIntLE(void *b, int loc, uint64_t val, size_t len) {
  assert_valid_range((Buffer *)b, loc, len);
  while (len--) {
    ((Buffer *)b)->data[loc++] = (uint8_t)val;
    val >>= 8;
  }
}

uint64_t getBufferUIntLE(void *b, int loc, size_t len) {
  assert_valid_range((Buffer *)b, loc, len);
  uint64_t r = 0;
  loc += len;
  while (len--) {
    r <<= 8;
    r += (uint8_t)(((Buffer *)b)->data[--loc]);
  }
  return r;
}

void setBufferDouble(void *buffer, int loc, double val) {
  union {
    double d;
    uint64_t i;
  } tmp;
  tmp.d = val;
  setBufferUIntLE(buffer, loc, tmp.i, 8);
}

void setBufferString(void *buffer, int loc, char *str) {
  Buffer *b = buffer;
  size_t len = strlen(str);
  assert_valid_range(b, loc, len);
  memcpy((b->data) + loc, str, len);
}

double getBufferDouble(void *buffer, int loc) {
  union {
    double d;
    uint64_t i;
  } tmp;
  tmp.i = getBufferUIntLE(buffer, loc, 8);
  return tmp.d;
}

char *getBufferString(void *buffer, int loc, int len) {
  Buffer *b = buffer;
  assert_valid_range(b, loc, len);
  char *s = (char *)(b->data + loc);
  char *rs = (char *)IDRIS2_MALLOC(len + 1);
  strncpy(rs, s, len);
  rs[len] = '\0';
  return rs;
}
