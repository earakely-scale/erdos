/* Exact maximum Sidon subset of a finite set of integers.
   Input (stdin): n, then n distinct integers.  Output: size, then a witness.
   A subset S of Z is Sidon iff all differences a-b (a>b, a,b in S) are distinct.
   Russian-doll search: R[i] = max Sidon subset of A[i..n-1], computed for
   i = n-1 down to 0; R[i] is R[i+1] or R[i+1]+1, and we search only for a
   subset of size R[i+1]+1 that contains A[i], pruning with s + R[t] < target. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static long *A; static int n; static int *R; static unsigned char *used;
static int sel[256], best[256], target, found;
static long nodes = 0;
static int *cand[257]; static int ncand[257];
/* cand[s] = indices t > last compatible with the s chosen elements */
static void dfs(int s, int last) {
  if (s == target) { found = 1; memcpy(best, sel, sizeof(int)*s); return; }
  int *C = cand[s], nc = ncand[s];
  for (int q = 0; q < nc; q++) {
    int t = C[q];
    if (s + R[t] < target) return;          /* R non-increasing in t */
    if (s + (nc - q) < target) return;      /* not enough candidates left */
    nodes++;
    int k;
    for (k = 0; k < s; k++) used[A[t] - A[sel[k]]] = 1;
    sel[s] = t;
    /* filter remaining candidates */
    int *D = cand[s+1], nd = 0;
    for (int r = q + 1; r < nc; r++) {
      int u = C[r], ok = 1;
      if (used[A[u] - A[t]]) continue;
      for (k = 0; k <= s; k++) if (used[A[u] - A[sel[k]]]) { ok = 0; break; }
      if (ok) D[nd++] = u;
    }
    ncand[s+1] = nd;
    if (s + 1 + nd >= target) dfs(s + 1, t);
    for (k = 0; k < s; k++) used[A[t] - A[sel[k]]] = 0;
    if (found) return;
  }
}
static int cmp(const void *a, const void *b){ long x=*(long*)a,y=*(long*)b; return (x>y)-(x<y);}
int main(void) {
  if (scanf("%d", &n) != 1) return 1;
  A = malloc(sizeof(long)*n); R = calloc(n+1, sizeof(int));
  for (int i = 0; i < n; i++) if (scanf("%ld", &A[i]) != 1) return 1;
  qsort(A, n, sizeof(long), cmp);
  long span = A[n-1] - A[0];
  used = calloc(span + 1, 1);
  int bestw[256]; int bestsz = 0;
  R[n] = 0;
  for (int d = 0; d <= 256; d++) cand[d] = malloc(sizeof(int)*(n+1));
  for (int i = n - 1; i >= 0; i--) {
    target = R[i+1] + 1; found = 0;
    sel[0] = i; ncand[1] = 0;
    for (int t = i + 1; t < n; t++) cand[1][ncand[1]++] = t;
    dfs(1, i);
    if (found) { R[i] = target; bestsz = target; memcpy(bestw, best, sizeof(int)*target); }
    else R[i] = R[i+1];
  }
  printf("%d %ld\n", R[0], nodes);
  for (int k = 0; k < bestsz; k++) printf("%ld ", A[bestw[k]]);
  printf("\n");
  return 0;
}
