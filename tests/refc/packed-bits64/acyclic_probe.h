#ifndef IDRIS2_ACYCLIC_PROBE_H
#define IDRIS2_ACYCLIC_PROBE_H

#include "runtime.h"

static inline uint64_t inspect_reused_cell(Value *cell) {
  return (uint64_t)(uintptr_t)cell | (uint64_t)idris2_isAcyclicValue(cell);
}

#endif
