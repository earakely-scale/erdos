/* Exhaustive check of Conjecture S7 on H = C_n (odd n), full-support patterns, over EVERY priority
   order of the n edges (top edge fixed to {0,1} by rotation).  Where one copy is edgeless the vertex
   order matters; there we use, split by split, the largest |K| over all vertex orders, so a pass covers
   every abstract priority rule (edge list + vertex list), hence every maximum-a rule.
   Output: max over (order, I) of the split sum / 2^{|D|} as a fraction, and the number of (order, I) above 2.
   Sampling mode (for n = 13..17, out of reach exhaustively): `s7_exhaust N r COUNT SEED [SECOND]` runs the same
   bound on COUNT random edge lists with edge 0 first (and edge SECOND second, if given), drawn by a splitmix64
   Fisher-Yates shuffle from SEED, over every I with I & {0,1} empty (the rest by the top-edge lemma).
   Open mode (S7.md section 5): `s7_exhaust N o [SECOND 1]` evaluates the same bound only at the open patterns: I misses
   the top edge, does not contain the last edge e*, and every edge e wins on I + e.  It reports the maximum separately
   for the tight shape (edges {n-1,0} and {1,2} are listed second and third, and I contains n-1 and 2) and off it. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, full;
static int emask[32];
static int perm[32];
static int top[1 << 17], pvE[1 << 17];
static int skiptop = 0;
static int openmode = 0;   /* mode o: open patterns only, maxima on and off the tight shape (S7.md section 5) */
static long long n_open = 0, n_open_tight_off = 0, n_open_tight_on = 0, off_num = 0, off_den = 1, on_num = 0, on_den = 1;
static int off_perm[32], off_I = -1;
static int lemD = 0;   /* mode d: Lemma D (S7.md section 4), |K & A| with A = the alternating set through the last edge */
static long long n_skipped = 0, n_orders = 0, n_bad = 0, best_num = 0, best_den = 1;
static int best_perm[32], best_I;
static int pc(int x) { return __builtin_popcount(x); }

static void eval_order(void) {
  int Y, v, j;
  for (Y = 0; Y <= full; Y++) {
    top[Y] = -1;
    for (j = 0; j < n; j++) if ((emask[perm[j]] & Y) == emask[perm[j]]) { top[Y] = perm[j]; break; }
  }
  for (Y = 0; Y <= full; Y++) {
    int s = 0;
    if (top[Y] >= 0)
      for (v = 0; v < n; v++) {
        int Z = Y | (1 << v);
        if (emask[top[Z]] >> v & 1) s |= 1 << v;
      }
    pvE[Y] = s;
  }
  int A = full;
  if (lemD) {   /* last edge {j, j+1}: A = {j+1, j+3, ..., j+2k+1 = j}, k+1 vertices, only H-edge inside is {j, j+1} */
    int j = perm[n - 1];
    A = 0;
    for (int i = 0; i <= n / 2; i++) A |= 1 << ((j + 1 + 2 * i) % n);
  }
  for (int I = 0; I <= full; I++) {
    if (skiptop && (I & 3)) { n_skipped++; continue; }
    int shape = 0;
    if (openmode) {
      int last = perm[n - 1], lose = 0;
      if ((I & 3) || (I & emask[last]) == emask[last]) continue;   /* top-edge lemma, Lemma D_I */
      for (j = 0; j < n && !lose; j++) lose = top[I | emask[j]] != j;  /* losing-edge reduction (Lemma L) */
      if (lose) continue;
      n_open++;
      shape = ((perm[1] == 1 && perm[2] == n - 1) || (perm[1] == n - 1 && perm[2] == 1))
              && (I >> (n - 1) & 1) && (I >> 2 & 1);
    }
    int D = full & ~I;
    long long tot = 0;
    int S = D;
    while (1) {
      int T = D & ~S, X = I | S, Xp = I | T, k;
      if (top[X] >= 0 && top[Xp] >= 0) k = pc(pvE[X] & pvE[Xp] & A);
      else if (top[X] < 0) k = ((X & A & pvE[Xp]) != 0) + pc(emask[top[Xp]] & T & A);
      else k = ((Xp & A & pvE[X]) != 0) + pc(emask[top[X]] & S & A);
      tot += k;
      if (S == 0) break;
      S = (S - 1) & D;
    }
    long long den = 1LL << pc(D);
    if (tot > (lemD ? 1 : 2) * den) n_bad++;
    if (openmode) {
      if (shape) {
        n_open_tight_on += tot == 2 * den;
        if (tot * on_den > on_num * den) { on_num = tot; on_den = den; }
      } else {
        n_open_tight_off += tot == 2 * den;
        if (tot * off_den > off_num * den) { off_num = tot; off_den = den; off_I = I; memcpy(off_perm, perm, sizeof perm); }
      }
    }
    if (tot * best_den > best_num * den) {
      best_num = tot; best_den = den; best_I = I;
      memcpy(best_perm, perm, sizeof perm);
    }
  }
  n_orders++;
}


/* Exact mode (cross-check): stdin has lines "e_1 .. e_n v_1 .. v_n" (edge list, then vertex list;
   edge j = {j, j+1 mod n}).  For each rule, f and pv come straight from the definitions, and the
   program prints the exact split sums for I = 0 .. 2^n - 1.  It also asserts, split by split, that
   the exact |K| is at most the vertex-order-free bound used by the exhaustive mode. */
static int fY[1 << 17], pvY[1 << 17];
static int xcheck(void) {
  int ord[17], vord[17], rules = 0;   /* n <= 17 */
  while (1) {
    for (int j = 0; j < n; j++) if (scanf("%d", &ord[j]) != 1) { fprintf(stderr, "xcheck: %d rules, all splits within the bound\n", rules); return 0; }
    for (int j = 0; j < n; j++) if (scanf("%d", &vord[j]) != 1) return 2;
    for (int j = 0; j < n; j++) perm[j] = ord[j];
    for (int Y = 0; Y <= full; Y++) {
      int f = 0;
      for (int j = 0; j < n && !f; j++) if ((emask[ord[j]] & Y) == emask[ord[j]]) f = emask[ord[j]];
      for (int j = 0; j < n && !f; j++) if (Y >> vord[j] & 1) f = 1 << vord[j];
      fY[Y] = f;
      top[Y] = -1;
      for (int j = 0; j < n; j++) if ((emask[ord[j]] & Y) == emask[ord[j]]) { top[Y] = ord[j]; break; }
    }
    for (int Y = 0; Y <= full; Y++) {
      int s = 0, e = 0;
      for (int v = 0; v < n; v++) {
        if (fY[Y | (1 << v)] >> v & 1) s |= 1 << v;
        if (top[Y] >= 0 && (emask[top[Y | (1 << v)]] >> v & 1)) e |= 1 << v;
      }
      pvY[Y] = s; pvE[Y] = e;
    }
    for (int I = 0; I <= full; I++) {
      int D = full & ~I, S = D;
      long long tot = 0;
      while (1) {
        int T = D & ~S, X = I | S, Xp = I | T, k, kb;
        k = pc(pvY[X] & pvY[Xp]);
        if (top[X] >= 0 && top[Xp] >= 0) kb = pc(pvE[X] & pvE[Xp]);
        else if (top[X] < 0) kb = ((X & pvE[Xp]) != 0) + pc(emask[top[Xp]] & T);
        else kb = ((Xp & pvE[X]) != 0) + pc(emask[top[X]] & S);
        if (top[X] < 0 && top[Xp] < 0) { fprintf(stderr, "both copies edgeless\n"); return 3; }
        if (top[X] >= 0 && top[Xp] >= 0 && k != kb) { fprintf(stderr, "edge-only mismatch\n"); return 4; }
        if (k > kb) { fprintf(stderr, "bound violated\n"); return 5; }
        tot += k;
        if (S == 0) break;
        S = (S - 1) & D;
      }
      printf("%lld%c", tot, I == full ? '\n' : ' ');
    }
    rules++;
  }
}

static void rec(int pos, int used) {
  if (pos == n) { eval_order(); return; }
  for (int j = 1; j < n; j++) if (!(used >> j & 1)) { perm[pos] = j; rec(pos + 1, used | (1 << j)); }
}

static unsigned long long rng_state;
static unsigned long long splitmix64(void) {
  unsigned long long z = (rng_state += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

static int sample(int count, int second) {
  int first = second > 0 ? 2 : 1;
  skiptop = 1;
  for (int c = 0; c < count; c++) {
    int m = 0;
    perm[0] = 0;
    if (second > 0) perm[1] = second;
    for (int j = 1; j < n; j++) if (j != second) perm[first + m++] = j;
    for (int i = n - 1; i > first; i--) {   /* Fisher-Yates on positions first..n-1 */
      int r = first + (int)(splitmix64() % (unsigned long long)(i - first + 1));
      int t = perm[i]; perm[i] = perm[r]; perm[r] = t;
    }
    eval_order();
  }
  return 0;
}

int main(int argc, char **argv) {
  int xc = argc > 2 && argv[2][0] == 'x';
  n = atoi(argv[1]);
  if (n < 5 || n > 17 || n % 2 == 0) { fprintf(stderr, "n must be odd, 5..17\n"); return 2; }
  full = (1 << n) - 1;
  for (int j = 0; j < n; j++) emask[j] = (1 << j) | (1 << ((j + 1) % n));
  if (xc) return xcheck();
  perm[0] = 0;
  if (argc > 2 && argv[2][0] == 'd') { lemD = 1; argv++; argc--; }
  if (argc > 2 && argv[2][0] == 'o') { openmode = 1; argv++; argc--; }  /* `s7_exhaust N d ...`: same modes for Lemma D */
  if (argc > 2 && argv[2][0] == 'r') {
    if (argc < 5) { fprintf(stderr, "usage: s7_exhaust N r COUNT SEED [SECOND]\n"); return 2; }
    rng_state = strtoull(argv[4], 0, 10);
    sample(atoi(argv[3]), argc > 5 ? atoi(argv[5]) : 0);
  } else {
    /* optional: argv[2] = index of the second edge, to split the work */
    if (argc > 3) skiptop = atoi(argv[3]);
    if (argc > 2 && atoi(argv[2]) > 0) { int s = atoi(argv[2]); perm[1] = s; rec(2, 1 | (1 << s)); }
    else if (n > 13) { fprintf(stderr, "exhaustive mode needs n <= 13; use r\n"); return 2; }
    else rec(1, 1);
  }
  long long g = best_num, h = best_den, t;
  while (h) { t = g % h; g = h; h = t; }
  printf("%sC_%d: %lld edge orders, max split average (adversarial vertex order) = %lld/%lld, (order, I) above %d: %lld, skipped (I meets the top edge) %lld\n",
         lemD ? "Lemma D (|K & A|, bound 1): " : "", n, n_orders, best_num / g, best_den / g, lemD ? 1 : 2, n_bad, n_skipped);
  if (openmode) {
    long long a = on_num, b = on_den, c = off_num, d = off_den;
    while (b) { t = a % b; a = b; b = t; }
    while (d) { t = c % d; c = d; d = t; }
    printf("open patterns: %lld; tight shape: max %lld/%lld, tight %lld; off the shape: max %lld/%lld, tight %lld; "
           "worst off-shape order:", n_open, on_num / a, on_den / a, n_open_tight_on, off_num / c, off_den / c, n_open_tight_off);
    for (int j = 0; j < n; j++) printf(" %d", off_perm[j]);
    printf("  I = %#x\n", off_I);
  }
  printf("worst order:");
  for (int j = 0; j < n; j++) printf(" %d", best_perm[j]);
  printf("  I = %#x\n", best_I);
  return 0;
}
