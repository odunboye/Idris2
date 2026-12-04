/* Scalar div/mod helpers must agree with the boxed runtime functions. */
#include "runtime.h"
#include <stdio.h>
#include <stdlib.h>
static uint64_t st = 88172645463325252ULL;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
int main(void) {
  int64_t edge[] = {0, 1, -1, 2, -2, 3, -3, 7, -7, 1000003, -1000003, INT64_MAX, INT64_MIN,
                    INT64_MAX - 1, INT64_MIN + 1, 1LL << 32, -(1LL << 32), 255, -128, 127};
  int ne = sizeof edge / sizeof *edge; long bad = 0, n = 0;
  for (long i = 0; i < 4000000; i++) {
    int64_t a, b;
    if (i < (long)ne * ne) { a = edge[i / ne]; b = edge[i % ne]; }
    else { a = (int64_t)rnd(); b = (int64_t)rnd(); int s = rnd() % 4;
           if (s == 0) b >>= 40; else if (s == 1) a >>= 50, b >>= 55; else if (s == 2) b = edge[rnd() % ne]; }
    if (b == 0) continue;
    if (a == INT64_MIN && b == -1) continue; /* boxed version is UB here; scalar wraps */
    int64_t m = idris2_vp_to_Int64(idris2_mod_Int64(idris2_mkInt64(a), idris2_mkInt64(b)));
    int64_t d = idris2_vp_to_Int64(idris2_div_Int64(idris2_mkInt64(a), idris2_mkInt64(b)));
    n++;
    if (m != idris2_scalar_mod_i64(a, b) || d != idris2_scalar_div_i64(a, b)) {
      if (bad++ < 5) printf("MISMATCH a=%lld b=%lld boxed mod=%lld div=%lld scalar mod=%lld div=%lld\n", (long long)a, (long long)b, (long long)m, (long long)d, (long long)idris2_scalar_mod_i64(a, b), (long long)idris2_scalar_div_i64(a, b));
    }
  }
  printf("%ld pairs compared, %ld mismatches\n", n, bad);
  return bad != 0;
}
