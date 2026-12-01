#ifndef IDRIS2_FIELD_PROBE_H
#define IDRIS2_FIELD_PROBE_H

#include <stddef.h>
#include <stdint.h>

static inline int64_t field_probe_use(void *first, void *second) {
  return first == NULL && second == NULL;
}

#endif
