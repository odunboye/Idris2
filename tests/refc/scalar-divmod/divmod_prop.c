/* Scalar div/mod helpers and the boxed runtime functions must both agree with
 * an independent euclidean oracle computed in 128-bit arithmetic (no overflow).
 */
#include "runtime.h"
#include <stdio.h>
#include <stdlib.h>
static uint64_t st = 88172645463325252ULL;
static uint64_t rnd(void) {
  st ^= st << 13;
  st ^= st >> 7;
  st ^= st << 17;
  return st;
}
int main(void) {
  int64_t edge[] = {0,
                    1,
                    -1,
                    2,
                    -2,
                    3,
                    -3,
                    7,
                    -7,
                    1000003,
                    -1000003,
                    INT64_MAX,
                    INT64_MIN,
                    INT64_MAX - 1,
                    INT64_MIN + 1,
                    1LL << 32,
                    -(1LL << 32),
                    255,
                    -128,
                    127};
  int ne = sizeof edge / sizeof *edge;
  long bad = 0, n = 0;
  for (long i = 0; i < 4000000; i++) {
    int64_t a, b;
    if (i < (long)ne * ne) {
      a = edge[i / ne];
      b = edge[i % ne];
    } else {
      a = (int64_t)rnd();
      b = (int64_t)rnd();
      int s = rnd() % 4;
      if (s == 0)
        b >>= 40;
      else if (s == 1)
        a >>= 50, b >>= 55;
      else if (s == 2)
        b = edge[rnd() % ne];
    }
    if (b == 0)
      continue;
    if (a == INT64_MIN && b == -1)
      continue; /* boxed version is UB here; scalar wraps */
    __int128 A = a, B = b, absB = B < 0 ? -B : B;
    __int128 refm = ((A % B) + absB) % absB;
    __int128 refd = (A - refm) / B;
    Value *boxed_a = idris2_mkInt64(a);
    Value *boxed_b = idris2_mkInt64(b);
    Value *boxed_mod = idris2_mod_Int64(boxed_a, boxed_b);
    Value *boxed_div = idris2_div_Int64(boxed_a, boxed_b);
    int64_t bm = idris2_vp_to_Int64(boxed_mod);
    int64_t bd = idris2_vp_to_Int64(boxed_div);
    idris2_removeReference(boxed_mod);
    idris2_removeReference(boxed_div);
    idris2_removeReference(boxed_a);
    idris2_removeReference(boxed_b);
    int64_t sm = idris2_scalar_mod_i64(a, b), sd = idris2_scalar_div_i64(a, b);
    n++;
    if (bm != refm || bd != refd || sm != refm || sd != refd) {
      if (bad++ < 5)
        printf("MISMATCH a=%lld b=%lld oracle mod=%lld div=%lld boxed mod=%lld "
               "div=%lld scalar mod=%lld div=%lld\n",
               (long long)a, (long long)b, (long long)refm, (long long)refd,
               (long long)bm, (long long)bd, (long long)sm, (long long)sd);
    }
  }
  printf("%ld pairs compared, %ld mismatches\n", n, bad);
  return bad != 0;
}
