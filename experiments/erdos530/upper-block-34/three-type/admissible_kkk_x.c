/* Independent recount of labelled admissible triples (A,X,Y), |A|=|X|=|Y|=k, in Z_N or a product of cyclic groups.
   Written separately from admissible_kkk.c, with a different reduction and different tests:

   - The affine reduction is applied to X, not A. X runs over the k-subsets with k(k+1)/2
     distinct sums (Sidon with doubled summands) whose rank in the combinatorial number system is
     the least among all images u X + t (u a coordinatewise unit). The weight is the number of distinct images.
     Since z -> u z + t applied to all three sets preserves (i)-(iv), the labelled count is the sum
     over representatives X of weight(X) times the number of (A,Y) for that X.
   - A is built by depth-first search using only necessary conditions: A Sidon (sums), D_A
     disjoint from D_X ((i)), and no off-diagonal sum a + a' (a != a') in X + X ((iii)).
   - Y is built from the residues allowed against every x by (ii) and (iv); its partial gaps must
     avoid D_A and D_X and repeat nothing ((i)).
   - Every complete triple is then rechecked from scratch by full(), a transcription of the
     accepted predicate cyclic_conditions (check_examples.py), and counted only if it passes.
     The pruning above only discards triples that full() would reject.

   Usage: admissible_kkk_x N k [cyclic factors of N]   (N <= 128) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "product_group.h"

static int N, K;

/* full check of (i)-(iv), straight from the statement */
static int full(const int *A, const int *X, const int *Y) {
    static int cnt[128];
    const int *S[3] = {A, X, Y};
    memset(cnt, 0, sizeof cnt);
    for (int s = 0; s < 3; s++)                     /* (i): all directed differences distinct */
        for (int i = 0; i < K; i++)
            for (int j = 0; j < K; j++)
                if (i != j && cnt[group_sub(S[s][i], S[s][j])]++) return 0;
    for (int s = 0; s < 3; s++) {                   /* Sidon with repeated summands, by sums */
        int sc[128] = {0};
        for (int i = 0; i < K; i++)
            for (int j = i; j < K; j++)
                if (sc[group_add(S[s][i], S[s][j])]++) return 0;
    }
    int dA[128] = {0}, off[128] = {0}, alls[128] = {0};
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            if (i != j) { dA[group_sub(A[i], A[j])] = 1; off[group_add(A[i], A[j])] = 1; }
            alls[group_add(A[i], A[j])] = 1;
        }
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            if (dA[group_sub(X[i], Y[j])]) return 0;      /* (ii) */
            if (off[group_add(X[i], X[j])]) return 0;     /* (iii) */
            if (alls[group_add(X[i], Y[j])]) return 0;    /* (iv) */
        }
    return 1;
}

static int A[12], X[12], Y[12];
static int dX[128], sXX[128];           /* gaps of X; sums x + x' */
static int usedGap[128];                /* gaps in use: D_X, then D_A, then D_Y */
static unsigned long long weightX, total, leaves, rejected;
static unsigned long long covhist[129];
static int haveW = 0, WA[12], WX[12], WY[12];

static void leaf(void) {
    leaves++;
    if (!full(A, X, Y)) { rejected++; return; }
    total += weightX;
    int cov[128] = {0}, c = 0;
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            int v[3] = {group_sub(X[i], A[j]), group_sub(A[j], X[i]), group_sub(Y[i], A[j])};
            for (int t = 0; t < 3; t++) if (!cov[v[t]]) { cov[v[t]] = 1; c++; }
        }
    covhist[c] += weightX;
    if (!haveW) { haveW = 1; memcpy(WA, A, sizeof A); memcpy(WX, X, sizeof X); memcpy(WY, Y, sizeof Y); }
}

static int allowedY[128];

static void searchY(int d, int start) {
    if (d == K) { leaf(); return; }
    for (int y = start; y < N; y++) {
        if (!allowedY[y]) continue;
        int g[24], ng = 0, ok = 1;
        for (int i = 0; i < d && ok; i++) {
            int g1 = group_sub(y, Y[i]), g2 = group_sub(Y[i], y);
            if (g1 == g2 || usedGap[g1] || usedGap[g2]) ok = 0;
            else { usedGap[g1] = usedGap[g2] = 1; g[ng++] = g1; g[ng++] = g2; }
        }
        if (ok) { Y[d] = y; searchY(d + 1, y + 1); }
        for (int i = 0; i < ng; i++) usedGap[g[i]] = 0;
    }
}

static int sA[128];   /* sums of A so far, with multiplicity of pairs (for Sidon) */

static void searchA(int d, int start) {
    if (d == K) {
        int dA[128] = {0}, alls[128] = {0};
        for (int i = 0; i < K; i++)
            for (int j = 0; j < K; j++) {
                if (i != j) dA[group_sub(A[i], A[j])] = 1;
                alls[group_add(A[i], A[j])] = 1;
            }
        int n = 0;
        for (int y = 0; y < N; y++) {
            int ok = 1;
            for (int i = 0; i < K && ok; i++)
                if (dA[group_sub(X[i], y)] || alls[group_add(X[i], y)]) ok = 0;
            allowedY[y] = ok; n += ok;
        }
        if (n >= K) searchY(0, 0);
        return;
    }
    for (int a = start; a < N; a++) {
        /* new sums a + A[i] (i < d) and 2a must be new among the sums of A (Sidon);
           new off-diagonal sums a + A[i] must avoid X + X ((iii));
           new gaps +-(a - A[i]) must avoid D_X and earlier gaps ((i)). */
        int ok = 1, sums[13], ns = 0, g[24], ng = 0;
        int s2 = group_add(a, a);
        if (sA[s2]) ok = 0; else { sA[s2] = 1; sums[ns++] = s2; }
        for (int i = 0; i < d && ok; i++) {
            int s = group_add(a, A[i]);
            if (sA[s] || sXX[s]) { ok = 0; break; }
            sA[s] = 1; sums[ns++] = s;
            int g1 = group_sub(a, A[i]), g2 = group_sub(A[i], a);
            if (g1 == g2 || usedGap[g1] || usedGap[g2]) { ok = 0; break; }
            usedGap[g1] = usedGap[g2] = 1; g[ng++] = g1; g[ng++] = g2;
        }
        if (ok) { A[d] = a; searchA(d + 1, a + 1); }
        for (int i = 0; i < ns; i++) sA[sums[i]] = 0;
        for (int i = 0; i < ng; i++) usedGap[g[i]] = 0;
    }
}

static unsigned long long binom[130][12];
static unsigned long long rank_of(const int *s) {
    unsigned long long r = 0;
    for (int i = 0; i < K; i++) r += binom[s[i]][i + 1];
    return r;
}
static int cmpi(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static int cmpu(const void *a, const void *b) {
    unsigned long long x = *(const unsigned long long *)a, y = *(const unsigned long long *)b;
    return x < y ? -1 : x > y;
}
static unsigned long long nsidon, nreps;

/* is X the least-rank member of its affine orbit? if so return the orbit size, else 0 */
static unsigned long long rep_weight(void) {
    unsigned long long r0 = rank_of(X);
    unsigned long long *ranks = malloc(sizeof(unsigned long long) * group_unit_count * N);
    int img[12], n = 0;
    for (int u = 0; u < group_unit_count; u++)
        for (int t = 0; t < N; t++) {
            for (int i = 0; i < K; i++) img[i] = group_affine(u, X[i], t);
            qsort(img, K, sizeof(int), cmpi);
            unsigned long long r = rank_of(img);
            if (r < r0) { free(ranks); return 0; }
            ranks[n++] = r;
        }
    /* count distinct ranks */
    qsort(ranks, n, sizeof(unsigned long long), cmpu);
    unsigned long long distinct = 0;
    for (int i = 0; i < n; i++) if (i == 0 || ranks[i] != ranks[i - 1]) distinct++;
    free(ranks);
    return distinct;
}

static void enumX(int d, int start) {
    if (d == K) {
        /* Sidon by sums: k(k+1)/2 distinct sums */
        int sc[128] = {0};
        for (int i = 0; i < K; i++)
            for (int j = i; j < K; j++)
                if (sc[group_add(X[i], X[j])]++) return;
        nsidon++;
        unsigned long long w = rep_weight();
        if (!w) return;
        nreps++;
        weightX = w;
        memset(dX, 0, sizeof dX); memset(sXX, 0, sizeof sXX); memset(usedGap, 0, sizeof usedGap);
        memset(sA, 0, sizeof sA);
        for (int i = 0; i < K; i++)
            for (int j = 0; j < K; j++) {
                if (i != j) { dX[group_sub(X[i], X[j])] = 1; usedGap[group_sub(X[i], X[j])] = 1; }
                sXX[group_add(X[i], X[j])] = 1;
            }
        searchA(0, 0);
        return;
    }
    for (int x = start; x < N; x++) { X[d] = x; enumX(d + 1, x + 1); }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s N k [cyclic factors of N]\n", argv[0]); return 2; }
    N = atoi(argv[1]); K = atoi(argv[2]);
    if (N < 3 || N > 128 || K < 1 || K > 11) return 2;
    if (!init_group(N, argc - 3, argv + 3)) {
        fprintf(stderr, "cyclic factors must be integers >= 2 with product N\n");
        return 2;
    }
    for (int n = 0; n < 130; n++)
        for (int j = 0; j < 12; j++)
            binom[n][j] = (j == 0) ? 1 : (n == 0 ? 0 : binom[n - 1][j - 1] + binom[n - 1][j]);
    enumX(0, 0);
    printf("N=%d k=%d: Sidon k-sets (by sums) %llu, affine orbits of X %llu\n", N, K, nsidon, nreps);
    printf("complete triples rechecked by full(): %llu, rejected by full(): %llu\n", leaves, rejected);
    printf("labelled admissible triples: %llu\n", total);
    printf("coverage distribution:");
    for (int c = 0; c <= N; c++) if (covhist[c]) printf(" %d:%llu", c, covhist[c]);
    printf("\n");
    if (haveW) {
        printf("first witness: A=");
        for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "{", WA[i]);
        printf("} X=");
        for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "{", WX[i]);
        printf("} Y=");
        for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "{", WY[i]);
        printf("}\n");
    } else printf("no admissible triple\n");
    return 0;
}
