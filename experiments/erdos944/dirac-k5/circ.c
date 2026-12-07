// Search circulant graphs C_n(S) that are 5-chromatic, vertex-critical and have no critical edge.
// usage: circ n1 n2
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int N;
static uint64_t adj[64];
static int col[64];

static int rec(int v, int k, int maxc) {
  if (v == N) return 1;
  for (int c = 0; c < k && c <= maxc + 1; c++) {
    int ok = 1;
    uint64_t m = adj[v] & ((1ULL << v) - 1);
    while (m) {
      int u = __builtin_ctzll(m);
      m &= m - 1;
      if (col[u] == c) { ok = 0; break; }
    }
    if (!ok) continue;
    col[v] = c;
    if (rec(v + 1, k, c > maxc ? c : maxc)) return 1;
  }
  return 0;
}

static int colorable(int k) { return rec(0, k, -1); }

int main(int argc, char **argv) {
  int n1 = atoi(argv[1]), n2 = atoi(argv[2]);
  for (int n = n1; n <= n2; n++) {
    int h = n / 2;
    long found = 0;
    for (uint64_t S = 1; S < (1ULL << h); S++) {
      // build graph
      N = n;
      for (int i = 0; i < n; i++) adj[i] = 0;
      for (int s = 1; s <= h; s++)
        if (S >> (s - 1) & 1)
          for (int i = 0; i < n; i++) {
            int j = (i + s) % n;
            adj[i] |= 1ULL << j;
            adj[j] |= 1ULL << i;
          }
      // degree must be at least 4 for 5-critical
      if (__builtin_popcountll(adj[0]) < 4) continue;
      if (colorable(4)) continue;
      if (!colorable(5)) continue;
      // vertex-critical: G - vertex (n-1) 4-colorable
      N = n - 1;
      uint64_t save[64];
      for (int i = 0; i < n; i++) save[i] = adj[i];
      for (int i = 0; i < n - 1; i++) adj[i] &= ~(1ULL << (n - 1));
      int vc = colorable(4);
      for (int i = 0; i < n; i++) adj[i] = save[i];
      N = n;
      if (!vc) continue;
      int nocrit = 1;
      for (int s = 1; s <= h && nocrit; s++)
        if (S >> (s - 1) & 1) {
          adj[0] &= ~(1ULL << s);
          adj[s] &= ~(1ULL << 0);
          if (colorable(4)) nocrit = 0;
          adj[0] = save[0];
          adj[s] = save[s];
        }
      if (!nocrit) continue;
      found++;
      printf("n=%d S=", n);
      for (int s = 1; s <= h; s++) if (S >> (s - 1) & 1) printf("%d,", s);
      printf(" deg=%d\n", __builtin_popcountll(adj[0]));
      fflush(stdout);
      if (found >= 5) break;
    }
    fprintf(stderr, "n=%d done found=%ld\n", n, found);
  }
  return 0;
}
