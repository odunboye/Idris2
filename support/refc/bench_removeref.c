/* bench_removeref.c — microbenchmark for idris2_removeReference overhead
 *
 * Measures lock overhead on leaf types (Int64, String) which are never cycle
 * candidates. Before CC_LOCK-before-fetch_sub, leaf types had zero mutex
 * overhead. After the fix, every removeReference acquires CC_LOCK even for
 * leaf types.
 *
 * Build variants:
 *   make bench-threads   — current code (CC_LOCK on every removeReference)
 *   make bench-nothreads — IDRIS2_NO_THREADS (no mutexes at all)
 */

#include <stdint.h>
#include <stdio.h>
#include <time.h>

#include "memoryManagement.h"

#define N_ITER  10000000
#define N_WARM  1000000

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

/* Benchmark: allocate one Int64, bump refcount, then remove — N_ITER times.
 * This exercises the removeReference fast path for a non-cyclable type. */
static double bench_int64(void) {
    /* warm up */
    for (int i = 0; i < N_WARM; i++) {
        Value *v = idris2_mkInt64(42 + i);
        Value *v2 = idris2_newReference(v);
        idris2_removeReference(v2);
        idris2_removeReference(v);
    }

    double t0 = now_ms();
    for (int i = 0; i < N_ITER; i++) {
        Value *v = idris2_mkInt64(42 + i);
        Value *v2 = idris2_newReference(v);
        idris2_removeReference(v2);
        idris2_removeReference(v);
    }
    return now_ms() - t0;
}

/* Benchmark: allocate one String, bump refcount, then remove — N_ITER times. */
static double bench_string(void) {
    for (int i = 0; i < N_WARM; i++) {
        Value *v = (Value *)idris2_mkString("hello world benchmark");
        Value *v2 = idris2_newReference(v);
        idris2_removeReference(v2);
        idris2_removeReference(v);
    }

    double t0 = now_ms();
    for (int i = 0; i < N_ITER; i++) {
        Value *v = (Value *)idris2_mkString("hello world benchmark");
        Value *v2 = idris2_newReference(v);
        idris2_removeReference(v2);
        idris2_removeReference(v);
    }
    return now_ms() - t0;
}

/* Benchmark: small constructor (arity-2) alloc/free — N_ITER times.
 * Constructors were already paying CC_LOCK before the fix (they are cycle
 * candidates). This is the control group — overhead should be unchanged. */
static double bench_constructor(void) {
    for (int i = 0; i < N_WARM; i++) {
        Value_Constructor *c = idris2_newConstructor(2, 0);
        c->args[0] = idris2_mkInt64(1);
        c->args[1] = idris2_mkInt64(2);
        Value *v2 = idris2_newReference((Value *)c);
        idris2_removeReference(v2);
        idris2_removeReference((Value *)c);
    }

    double t0 = now_ms();
    for (int i = 0; i < N_ITER; i++) {
        Value_Constructor *c = idris2_newConstructor(2, 0);
        c->args[0] = idris2_mkInt64(1);
        c->args[1] = idris2_mkInt64(2);
        Value *v2 = idris2_newReference((Value *)c);
        idris2_removeReference(v2);
        idris2_removeReference((Value *)c);
    }
    return now_ms() - t0;
}

int main(void) {
    double t_int64 = bench_int64();
    double t_string = bench_string();
    double t_ctor = bench_constructor();

    double ns_int64 = t_int64 * 1e6 / N_ITER;
    double ns_string = t_string * 1e6 / N_ITER;
    double ns_ctor = t_ctor * 1e6 / N_ITER;

    printf("bench_removeref  N=%d\n", N_ITER);
    printf("  Int64     : %7.1f ms  (%5.1f ns/iter)  [leaf — was no-lock before fix]\n",
           t_int64, ns_int64);
    printf("  String    : %7.1f ms  (%5.1f ns/iter)  [leaf — was no-lock before fix]\n",
           t_string, ns_string);
    printf("  Constructor:%7.1f ms  (%5.1f ns/iter)  [cycle candidate — always locked]\n",
           t_ctor, ns_ctor);
    return 0;
}
