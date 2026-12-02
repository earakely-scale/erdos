/* Exact maximum Z_m-Sidon subset of a given D ⊆ Z_m, by branch and bound.
   A set S ⊆ Z_m is Sidon (Mathlib IsSidon) iff a+b=c+d in S forces
   {a,b}={c,d}; equivalently the m-residues a-b over ordered pairs a≠b of S
   are pairwise distinct (this also excludes 2a=2b, i.e. b-a = m/2).
   Input (stdin), one instance per line:  m k d_1 ... d_k
   Output per line: m |D| best  nodes  elements-of-an-optimal-set
   Search is complete (no heuristics cut branches), so "best" is the exact
   maximum; the node count is reported. Optional argv[1]=lower bound hint
   (only used as a pruning threshold best>=hint-1; the result is exact as
   long as the true maximum is >= hint, which is then verified because a set
   of size >= hint is printed).                                            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXM 2048
static int m, nd, D[MAXM];
static int used[MAXM];      /* used[d]=1 if difference d (d!=0) already used */
static int S[MAXM], ns, best, bestS[MAXM];
static long long nodes;
static int nused;           /* number of nonzero residues used */

static void rec(int *cand, int nc) {
  nodes++;
  if (ns > best) { best = ns; memcpy(bestS, S, ns * sizeof(int)); }
  int newc[MAXM];
  for (int i = 0; i < nc; i++) {
    /* bound: size ns + (nc-i) */
    if (ns + (nc - i) <= best) return;
    /* difference-count bound: adding k elements needs 2k*ns + k(k-1) new
       residues among the m-1-nused free ones */
    int free_ = m - 1 - nused, k = best + 1 - ns;
    if (2LL * k * ns + (long long)k * (k - 1) > free_) return;
    int c = cand[i];
    /* add c: mark differences c-s, s-c */
    int ok = 1, nm = 0, marked[2 * MAXM];
    for (int j = 0; j < ns && ok; j++) {
      int d1 = (c - S[j] + m) % m, d2 = (S[j] - c + m) % m;
      if (used[d1]) { ok = 0; break; }
      used[d1] = 1; marked[nm++] = d1;
      if (used[d2]) { ok = 0; break; }
      used[d2] = 1; marked[nm++] = d2;
    }
    if (ok) {
      S[ns++] = c; nused += nm;
      int nn = 0;
      for (int t = i + 1; t < nc; t++) {
        int y = cand[t], good = 1;
        /* y must create fresh distinct differences with S */
        for (int j = 0; j < ns; j++) {
          int e1 = (y - S[j] + m) % m, e2 = (S[j] - y + m) % m;
          if (used[e1] || used[e2] || e1 == e2) { good = 0; break; }
        }
        if (good) {
          /* also y-s distinct among s in S and from s-y: check pairwise */
          for (int j = 0; j < ns && good; j++)
            for (int l = j + 1; l < ns; l++) {
              int a = (y - S[j] + m) % m, b = (y - S[l] + m) % m;
              int a2 = (S[j] - y + m) % m, b2 = (S[l] - y + m) % m;
              if (a == b2 || b == a2) { good = 0; break; } /* 2y=s_j+s_l */
            }
        }
        if (good) newc[nn++] = y;
      }
      rec(newc, nn);
      ns--; nused -= nm;
    }
    for (int j = 0; j < nm; j++) used[marked[j]] = 0;
  }
}

int main(int argc, char **argv) {
  int hint = argc > 1 ? atoi(argv[1]) : 0;
  while (scanf("%d %d", &m, &nd) == 2) {
    for (int i = 0; i < nd; i++) scanf("%d", &D[i]);
    memset(used, 0, sizeof used);
    ns = 0; best = hint > 0 ? hint - 1 : 0; nodes = 0; nused = 0;
    int bh = best;
    rec(D, nd);
    if (best == bh && hint > 0) { printf("%d %d FAIL_HINT %lld\n", m, nd, nodes); fflush(stdout); continue; }
    printf("%d %d %d %lld", m, nd, best, nodes);
    for (int i = 0; i < best; i++) printf(" %d", bestS[i]);
    printf("\n"); fflush(stdout);
  }
  return 0;
}
