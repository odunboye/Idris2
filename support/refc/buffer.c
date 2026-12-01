#include "buffer.h"
#include "idris2_config.h"
#include "refc_util.h"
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
