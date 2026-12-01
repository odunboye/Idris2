#pragma once

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
  int size;
  char data[];
} Buffer;

void *newBuffer(int bytes);

/* Internal buffer primitives. The dense API proves the element index and
 * fills the exact extent before publication. The frame decoder checks its
 * complete fixed extent before issuing unchecked word loads. */
void *idris2_newDenseBits64(int64_t bytes);
uint64_t idris2_getDenseBits64(void *buffer, int64_t offset);
void idris2_setDenseBits64(void *buffer, int64_t offset, uint64_t value);
void *idris2_affineDenseBits64(int64_t bytes, uint64_t seed, uint64_t step);
uint64_t idris2_sumDenseBits64(void *buffer, uint64_t initial);
void *idris2_quadraticDenseBits64(int64_t bytes, uint64_t seed);
void *idris2_generateDenseBits64(int64_t bytes, void *callback);
uint64_t idris2_foldDenseBits64(void *buffer, void *callback, uint64_t initial);

int getBufferSize(void *buffer);
void *idris2_decodeFixedTwoWords(void *type, void *buffer, int64_t offset,
                                 void *callback, void *fallback);
/* The portable Idris entry erases its result type before RefC lowering. */
#define idris2_decodeFixedTwoWordsValue(buffer, offset, callback, fallback)    \
  idris2_decodeFixedTwoWords(NULL, buffer, offset, callback, fallback)
uint8_t idris2_fixedBufferFits(void *buffer, int64_t offset, int64_t width);
uint64_t idris2_getFixedBufferField(void *buffer, int64_t offset,
                                    int64_t width);

void setBufferUIntLE(void *buffer, int loc, uint64_t val, size_t len);
#define setBufferUInt8(b, l, v)                                                \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 1);                                     \
  } while (0)
#define setBufferUInt16LE(b, l, v)                                             \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 2);                                     \
  } while (0)
#define setBufferUInt32LE(b, l, v)                                             \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 4);                                     \
  } while (0)
#define setBufferUInt64LE(b, l, v)                                             \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 8);                                     \
  } while (0)

#define setBufferByte(b, l, v)                                                 \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 1);                                     \
  } while (0)
#define setBufferInt16LE(b, l, v)                                              \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 2);                                     \
  } while (0)
#define setBufferInt32LE(b, l, v)                                              \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 4);                                     \
  } while (0)
#define setBufferInt64LE(b, l, v)                                              \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)v, 8);                                     \
  } while (0)

void setBufferDouble(void *buffer, int loc, double val);
void setBufferString(void *buffer, int loc, char *str);

void copyBuffer(void *from, int start, int len, void *to, int loc);

uint64_t getBufferUIntLE(void *buffer, int loc, size_t len);
#define getBufferUInt8(b, l) ((uint8_t)getBufferUIntLE(b, l, 1))
#define getBufferUInt16LE(b, l) ((uint16_t)getBufferUIntLE(b, l, 2))
#define getBufferUInt32LE(b, l) ((uint32_t)getBufferUIntLE(b, l, 4))
#define getBufferUInt64LE(b, l) ((uint64_t)getBufferUIntLE(b, l, 8))

#define getBufferByte(b, l) ((int64_t)getBufferUIntLE(b, l, 1))
#define getBufferInt8(b, l) ((int8_t)getBufferUIntLE(b, l, 1))
#define getBufferInt16LE(b, l) ((int16_t)getBufferUIntLE(b, l, 2))
#define getBufferInt32LE(b, l) ((int32_t)getBufferUIntLE(b, l, 4))
#define getBufferInt64LE(b, l) ((int64_t)getBufferUIntLE(b, l, 8))

#define setBufferInt8(b, l, v)                                                 \
  do {                                                                         \
    setBufferUIntLE(b, l, (uint64_t)(uint8_t)(int8_t)(v), 1);                  \
  } while (0)
double getBufferDouble(void *buffer, int loc);
char *getBufferString(void *buffer, int loc, int len);
