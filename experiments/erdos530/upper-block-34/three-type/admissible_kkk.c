/* Exhaustive count of labelled admissible triples (A,X,Y), |A|=|X|=|Y|=k, in Z_N or a product of cyclic groups.

   Admissible = conditions (i)-(iv) of Lemma 1 (NOTES.md §2) read modulo N, exactly as in the
   accepted predicate cyclic_conditions of check_examples.py:
     (i)   the k(k-1) directed nonzero differences of A, of X and of Y are 3k(k-1) distinct residues
           (this is Sidon with doubled summands, and D_A, D_X, D_Y pairwise disjoint);
     (ii)  x - y is not in D_A for x in X, y in Y;
     (iii) x + x' is not a + a' with a != a' (x = x' included);
     (iv)  x + y is not a + a' (a = a' included).

   Symmetry: z -> u z + t (u a coordinatewise unit), applied to all three sets, preserves (i)-(iv).
   A runs over one representative per affine orbit (the lexicographically first k-subset of the
   orbit met in lexicographic order); every (X,Y) is enumerated for that representative, and the
   count is multiplied by the size of the orbit of A. This counts labelled triples exactly: g maps
   the triples with first set A bijectively to those with first set gA.

   X and Y are enumerated by depth-first search over increasing k-tuples. The pruning rules are
   only the conditions themselves, applied as soon as both elements of an equation are chosen:
   a new element of X adds the gaps +-(x - x_i), which must be new and outside D_A and the gaps
   already used, and the sums x + x_i, 2x, which must avoid the off-diagonal sums of A (iii).
   Y is drawn from the residues y allowed by (ii) and (iv) against every x in X, with its gaps
   new and outside D_A and D_X. No other restriction is imposed.

   Output: number of Sidon k-sets, number of A orbits, labelled triple count, the distribution of
   the shift-2 coverage |(X-A) u (A-X) u (Y-A)| and of |X n Y|, and the first witness found.

   Usage: admissible_kkk N k [cyclic factors of N]        (N <= 128) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "product_group.h"

typedef unsigned __int128 u128;
static int N, K;
#define BIT(i) (((u128)1) << (i))

static int popc(u128 m) { return __builtin_popcountll((unsigned long long)m) + __builtin_popcountll((unsigned long long)(m >> 64)); }

/* rank of a sorted k-subset in the combinatorial number system */
static unsigned long long binom[130][12];
static unsigned long long rank_of(const int *s) {
    unsigned long long r = 0;
    for (int i = 0; i < K; i++) r += binom[s[i]][i + 1];
    return r;
}
static unsigned char *seen; /* bitmap over ranks */

static int A[12], X[12], Y[12];
static u128 DA, offA, allA, allowedAt[128];
static unsigned long long countAX, countAXY; /* per representative */
static unsigned long long covhist[129], meethist[13]; /* weighted, labelled */
static unsigned long long weightA;
static int haveWitness = 0, W_A[12], W_X[12], W_Y[12];

static void found_triple(void) {
    countAXY++;
    u128 cov = 0, mx = 0, my = 0;
    for (int i = 0; i < K; i++) { mx |= BIT(X[i]); my |= BIT(Y[i]); }
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            cov |= BIT(group_sub(X[i], A[j])) | BIT(group_sub(A[j], X[i])) | BIT(group_sub(Y[i], A[j]));
        }
    covhist[popc(cov)] += weightA;
    meethist[popc(mx & my)] += weightA;
    if (!haveWitness) {
        haveWitness = 1;
        memcpy(W_A, A, sizeof A); memcpy(W_X, X, sizeof X); memcpy(W_Y, Y, sizeof Y);
    }
}

/* Y search: choose Y[depth] > Y[depth-1] from allowed points P, gaps outside used */
static void searchY(int depth, int start, u128 P, u128 used) {
    if (depth == K) { found_triple(); return; }
    for (int y = start; y < N; y++) {
        if (!(P & BIT(y))) continue;
        u128 add = 0; int ok = 1;
        for (int i = 0; i < depth; i++) {
            int g1 = group_sub(y, Y[i]), g2 = group_sub(Y[i], y);
            u128 b1 = BIT(g1), b2 = BIT(g2);
            if (g1 == g2 || ((used | add) & (b1 | b2))) { ok = 0; break; }
            add |= b1 | b2;
        }
        if (!ok) continue;
        Y[depth] = y;
        searchY(depth + 1, y + 1, P, used | add);
    }
}

static void searchX(int depth, int start, u128 used, u128 P) {
    if (depth == K) {
        countAX++;
        searchY(0, 0, P, used);
        return;
    }
    for (int x = start; x < N; x++) {
        if (offA & BIT(group_add(x, x))) continue;                 /* (iii), x = x' */
        u128 add = 0; int ok = 1;
        for (int i = 0; i < depth; i++) {
            int g1 = group_sub(x, X[i]), g2 = group_sub(X[i], x);
            u128 b1 = BIT(g1), b2 = BIT(g2);
            if (g1 == g2 || ((used | add) & (b1 | b2))) { ok = 0; break; }   /* (i) */
            if (offA & BIT(group_add(x, X[i]))) { ok = 0; break; }               /* (iii) */
            add |= b1 | b2;
        }
        if (!ok) continue;
        X[depth] = x;
        u128 P2 = P & allowedAt[x];
        if (popc(P2) < K) continue;  /* fewer than k residues left for Y: no Y exists */
        searchX(depth + 1, x + 1, used | add, P2);
    }
}


static int cmp_int(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

/* mark the affine orbit of A as seen; return its size */
static unsigned long long mark_orbit(const int *a) {
    unsigned long long size = 0;
    int img[12];
    for (int ui = 0; ui < group_unit_count; ui++)
        for (int t = 0; t < N; t++) {
            for (int i = 0; i < K; i++) img[i] = group_affine(ui, a[i], t);
            qsort(img, K, sizeof(int), cmp_int);
            unsigned long long r = rank_of(img);
            if (!(seen[r >> 3] & (1 << (r & 7)))) { seen[r >> 3] |= 1 << (r & 7); size++; }
        }
    return size;
}

static unsigned long long nsidon = 0, norbits = 0, total = 0, totalAX = 0;

static void process_rep(void) {
    DA = offA = allA = 0;
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            if (i != j) { DA |= BIT(group_sub(A[i], A[j])); offA |= BIT(group_add(A[i], A[j])); }
            allA |= BIT(group_add(A[i], A[j]));
        }
    for (int x = 0; x < N; x++) {
        u128 m = 0;
        for (int y = 0; y < N; y++)
            if (!(DA & BIT(group_sub(x, y))) && !(allA & BIT(group_add(x, y)))) m |= BIT(y);   /* (ii), (iv) */
        allowedAt[x] = m;
    }
    countAX = countAXY = 0;
    u128 all = 0;
    for (int y = 0; y < N; y++) all |= BIT(y);
    searchX(0, 0, DA, all);
    total += weightA * countAXY;
    totalAX += weightA * countAX;
}

/* enumerate Sidon k-sets (distinct directed gaps) in lexicographic order */
static void searchA(int depth, int start, u128 used) {
    if (depth == K) {
        nsidon++;
        unsigned long long r = rank_of(A);
        if (seen[r >> 3] & (1 << (r & 7))) return;
        weightA = mark_orbit(A);
        norbits++;
        process_rep();
        return;
    }
    for (int a = start; a < N; a++) {
        u128 add = 0; int ok = 1;
        for (int i = 0; i < depth; i++) {
            int g1 = group_sub(a, A[i]), g2 = group_sub(A[i], a);
            u128 b1 = BIT(g1), b2 = BIT(g2);
            if (g1 == g2 || ((used | add) & (b1 | b2))) { ok = 0; break; }
            add |= b1 | b2;
        }
        if (!ok) continue;
        A[depth] = a;
        searchA(depth + 1, a + 1, used | add);
    }
}


int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s N k [cyclic factors of N]\n", argv[0]); return 2; }
    N = atoi(argv[1]); K = atoi(argv[2]);
    if (N < 2 || N > 128 || K < 1 || K > 11) { fprintf(stderr, "need 2<=N<=128, 1<=k<=11\n"); return 2; }
    if (!init_group(N, argc - 3, argv + 3)) {
        fprintf(stderr, "cyclic factors must be integers >= 2 with product N\n");
        return 2;
    }
    for (int n = 0; n < 130; n++)
        for (int j = 0; j < 12; j++)
            binom[n][j] = (j == 0) ? 1 : (n == 0 ? 0 : binom[n - 1][j - 1] + binom[n - 1][j]);
    unsigned long long nsub = binom[N][K];
    seen = calloc(nsub / 8 + 1, 1);
    if (!seen) { fprintf(stderr, "out of memory\n"); return 1; }
    searchA(0, 0, 0);
    printf("N=%d k=%d: Sidon k-sets %llu, affine orbits of A %llu\n", N, K, nsidon, norbits);
    printf("labelled pairs (A,X) with (i),(iii) and at least k residues allowed for Y: %llu\n", totalAX);
    printf("labelled admissible triples: %llu\n", total);
    printf("coverage distribution:");
    for (int c = 0; c <= N; c++) if (covhist[c]) printf(" %d:%llu", c, covhist[c]);
    printf("\n|X n Y| distribution:");
    for (int c = 0; c <= K; c++) if (meethist[c]) printf(" %d:%llu", c, meethist[c]);
    printf("\n");
    if (haveWitness) {
        printf("first witness: A=");
        for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "{", W_A[i]);
        printf("} X=");
        for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "{", W_X[i]);
        printf("} Y=");
        for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "{", W_Y[i]);
        printf("}\n");
    } else {
        printf("no admissible triple\n");
    }
    return 0;
}
