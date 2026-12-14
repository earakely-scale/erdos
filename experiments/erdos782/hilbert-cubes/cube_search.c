/* Erdős #782 (ii): Hilbert cubes a + {0,b_1} + ... + {0,b_d} inside the squares, d = 3 and 4.
 *
 * Every such cube with a square base a = A^2 has a + b_i = B_i^2 with B_i >= 0, and
 * b_i != 0 means B_i != A. Distinct generators give distinct B_i. So the cube's
 * points are squares exactly when
 *   B_i^2 + B_j^2 - A^2                (i < j),
 *   B_i^2 + B_j^2 + B_k^2 - 2 A^2      (i < j < k),
 *   B_1^2 + B_2^2 + B_3^2 + B_4^2 - 3 A^2   (d = 4)
 * are all squares. This program finds every such configuration with 1 <= A <= L and
 * 0 <= B_1 < B_2 < B_3 (< B_4) <= L, B_i != A. Each dimension-3 cube is counted once
 * per sorted triple. Lines "DIM4 ..." are dimension-4 cubes.
 *
 * Build and run:  cc -O2 -o cube_search cube_search.c -lm && ./cube_search 2000
 * Output (L = 300): 89 dimension-3 cubes, the first being A=2 B=(67,86,142), i.e.
 * a = 4, b = (4485, 7392, 20160). L = 500: 260. L = 2000: 2539 and no DIM4 line (under a minute).
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;

static int issq(ll n) {
  if (n < 0) return 0;
  ll r = (ll)sqrtl((long double)n);
  while (r * r > n) r--;
  while ((r + 1) * (r + 1) <= n) r++;
  return r * r == n;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s L\n", argv[0]); return 2; }
  int L = atoi(argv[1]);
  long found3 = 0, found4 = 0;
  size_t W = (size_t)L + 1;
  char *adj = malloc(W * W);
  if (!adj) return 1;
  for (ll A = 1; A <= L; A++) {
    for (size_t t = 0; t < W * W; t++) adj[t] = 0;
    for (ll x = 0; x <= L; x++) {
      if (x == A) continue;
      for (ll y = x + 1; y <= L; y++) {
        if (y == A) continue;
        if (issq(x * x + y * y - A * A)) adj[x * W + y] = adj[y * W + x] = 1;
      }
    }
    for (ll x = 0; x <= L; x++) {
      if (x == A) continue;
      for (ll y = x + 1; y <= L; y++) {
        if (!adj[x * W + y]) continue;
        for (ll z = y + 1; z <= L; z++) {
          if (!(adj[x * W + z] && adj[y * W + z] && issq(x * x + y * y + z * z - 2 * A * A)))
            continue;
          found3++;
          if (found3 <= 20)
            printf("A=%lld B=(%lld,%lld,%lld) a=%lld b=(%lld,%lld,%lld)\n", A, x, y, z, A * A,
                   x * x - A * A, y * y - A * A, z * z - A * A);
          for (ll w = z + 1; w <= L; w++) {
            if (adj[x * W + w] && adj[y * W + w] && adj[z * W + w] &&
                issq(x * x + y * y + w * w - 2 * A * A) &&
                issq(x * x + z * z + w * w - 2 * A * A) &&
                issq(y * y + z * z + w * w - 2 * A * A) &&
                issq(x * x + y * y + z * z + w * w - 3 * A * A)) {
              found4++;
              printf("DIM4 A=%lld B=(%lld,%lld,%lld,%lld)\n", A, x, y, z, w);
            }
          }
        }
      }
    }
  }
  printf("found %ld dimension-3, %ld dimension-4\n", found3, found4);
  free(adj);
  return 0;
}
