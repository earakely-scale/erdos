// Erdős #382 parts.ii: segmented search for long windows (computation only, not Lean-checked).
// Build and run:  gcc -O2 -o win win.c -lm && ./win N [MINLEN] [START]
// For each m in [START, N] with p^2 | m, where p is the largest prime factor of m (and m has no
// prime factor above sqrt(N)), it extends [u, v] around m while the neighbours have largest
// prime factor <= p, and prints "v-u u v m p" when v - u >= MINLEN (default 7).
// Each printed window satisfies FC's LargestPrimeRepeated u v (p is the largest prime of the
// product and p^2 | m). A window touching the 64-number segment margin is reported on stderr.
// ./win 60000000 6 reproduces search_60M.log's v - u >= 6 rows; win_1e10.log is ./win 10000000000 7.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int argc, char **argv) {
  uint64_t N = strtoull(argv[1], 0, 10); int MINLEN = argc > 2 ? atoi(argv[2]) : 7;
  uint64_t lo0 = argc > 3 ? strtoull(argv[3], 0, 10) : 2;
  uint32_t S = (uint32_t)sqrt((double)N) + 2;
  char *isc = calloc(S + 1, 1); uint32_t *pr = malloc(sizeof(uint32_t) * (S + 1)); int np = 0;
  for (uint32_t i = 2; i <= S; i++) if (!isc[i]) { pr[np++] = i; for (uint64_t j = (uint64_t)i * i; j <= S; j += i) isc[j] = 1; }
  const uint64_t L = 1 << 22, M = 64;
  uint64_t *res = malloc(8 * (L + 2 * M)); uint32_t *lp = malloc(4 * (L + 2 * M)); uint8_t *sq = malloc(L + 2 * M);
  long hits = 0;
  for (uint64_t lo = lo0; lo <= N; lo += L) {
    uint64_t a = lo > M + 1 ? lo - M : 1, b = lo + L + M; // [a,b)
    uint64_t n = b - a;
    for (uint64_t i = 0; i < n; i++) { res[i] = a + i; lp[i] = 0; sq[i] = 0; }
    for (int k = 0; k < np; k++) {
      uint64_t p = pr[k]; uint64_t s = (a + p - 1) / p * p;
      for (uint64_t x = s; x < b; x += p) { uint64_t i = x - a; int e = 0; while (res[i] % p == 0) { res[i] /= p; e++; } lp[i] = (uint32_t)p; sq[i] = e >= 2; }
    }
    uint64_t hi = lo + L < N + 1 ? lo + L : N + 1;
    for (uint64_t m = lo; m < hi; m++) {
      uint64_t i = m - a; if (res[i] != 1 || !sq[i]) continue;
      uint32_t p = lp[i]; uint64_t u = i, v = i;
      while (u > 0 && res[u - 1] == 1 && lp[u - 1] <= p && a + u - 1 >= 2) u--;
      while (v + 1 < n && res[v + 1] == 1 && lp[v + 1] <= p) v++;
      if (u == 0 || v + 1 == n) { fprintf(stderr, "window hits margin at m=%llu\n", (unsigned long long)m); }
      if (v - u >= (uint64_t)MINLEN) { printf("%llu %llu %llu %llu %u\n", (unsigned long long)(v - u), (unsigned long long)(a + u), (unsigned long long)(a + v), (unsigned long long)m, p); fflush(stdout); hits++; }
    }
  }
  fprintf(stderr, "done N=%llu hits=%ld\n", (unsigned long long)N, hits);
  return 0;
}
