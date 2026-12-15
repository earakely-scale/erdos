/* split_full.c: the checks of split_check.py on EVERY pattern of EVERY rule, without sampling (C, libc + pthreads).

   Reads weight vectors "idx a_0 ... a_{n-1}" (one per line, as printed by split_check.py --dump-weights) on stdin.
   For each vector a it builds the rule f by the same arc DP (exact 64-bit integers; a DP tie is a failure, since
   split_check.py redraws non-generic vectors), h(Y) = {v : v in f(Y + v)}, and checks on every pattern e in
   {0,1,2}^V and every split S of O = e^-1(1), with D = e^-1(2), A = D u S, B = D u (O - S), K = h(A) n h(B) n R:
     mu  sum_S |K(S)| <= k 2^|O|                         (the claim (OC_k); C_5 fails it, so --expect-fail)
     E   for every edge v,v+1: #splits with both in K <= #splits with both out of K       (Lemma E)
     I   if O has no edge, K(S) has no edge                                               (Lemma I)
     D   for a dominant y: y in h(Y) always; if y in Y then y in f(Y) and y-1, y+1 not in h(Y)   (Lemma D)
     F2  for a non-dominant strict local max y and every Y containing y: h(Y) from h' of the folded C_{n-2}
     F   for such y and every pattern with e_y = 2, every split: K - {x,y,z} = K' - {w}, |K| <= 1 + |K'|
   It also counts case Omega (R = V, no dominant vertex, no local max in D, O has an edge) and its max mu.

   Output: a summary, and a digest of the per-rule lines "idx num/den npat n_omega onum/oden" (max mu over all
   patterns as a reduced fraction; the same for Omega, -1/1 if none), FNV-1a 64 over the lines in idx order.
   split_check.py --digest prints the same digest, so the two programs can be compared rule by rule.
   Exit code 0 iff no check fails and exactly --expect-fail rules (default 0) have some mu(e) > k.

   Build: cc -O2 -pthread -o split_full split_full.c        Run: split_full N [--jobs J] [--expect-fail M] < weights */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>

#define MAXN 13
typedef long long ll;

typedef struct {
    int idx; ll a[MAXN];
    ll mun, mud; long npat; long omn; ll omnum, omden;
    int nover; ll ovn, ovd; int ovD, ovO;
    long nfail; char fail[160];
} Res;

static int N, K, FULL, NR, JOBS = 4, EXPECT = 0;
static Res *res;
static volatile int next_i = 0;

static int rot(int m, int n, int full) { return ((m >> 1) | (m << (n - 1))) & full; }
static ll gcdll(ll a, ll b) { if (a < 0) a = -a; while (b) { ll t = a % b; a = b; b = t; } return a; }

/* f[Y] for all Y; returns 1 on a DP tie (non-generic). */
static int rule(int n, const ll *a, int *f) {
    int full = (1 << n) - 1, T[MAXN][MAXN + 1];
    for (int s = 0; s < n; s++) {
        ll W[MAXN + 1]; int S[MAXN + 1];
        W[0] = 0; S[0] = 0; T[s][0] = 0;
        for (int L = 1; L < n; L++) {
            int v = (s + L - 1) % n;
            ll w1 = W[L - 1]; int s1 = S[L - 1];
            ll w2 = L >= 2 ? W[L - 2] : 0; int s2 = L >= 2 ? S[L - 2] : 0;
            if (w2 + a[v] == w1) return 1;
            if (w2 + a[v] > w1) { W[L] = w2 + a[v]; S[L] = s2 | 1 << v; } else { W[L] = w1; S[L] = s1; }
            T[s][L] = S[L];
        }
    }
    int c1 = T[1][n - 1], c2 = 1 | T[2][n - 3];
    ll w1 = 0, w2 = 0;
    for (int v = 0; v < n; v++) { if (c1 >> v & 1) w1 += a[v]; if (c2 >> v & 1) w2 += a[v]; }
    if (w1 == w2) return 1;
    f[full] = w1 > w2 ? c1 : c2;
    for (int Y = 0; Y < full; Y++) {
        int z = 0; while (Y >> z & 1) z++;
        int Sm = 0, v = (z + 1) % n, cnt = 0;
        while (cnt < n - 1) {
            if (Y >> v & 1) {
                int st = v, L = 0;
                while ((Y >> v & 1) && cnt < n - 1) { L++; v = (v + 1) % n; cnt++; }
                Sm |= T[st][L];
            } else { v = (v + 1) % n; cnt++; }
        }
        f[Y] = Sm;
    }
    return 0;
}

static void h_of(int n, const int *f, int *h) {
    for (int Y = 0; Y < 1 << n; Y++) {
        int m = 0;
        for (int v = 0; v < n; v++) if (f[Y | 1 << v] >> v & 1) m |= 1 << v;
        h[Y] = m;
    }
}

static void addfail(Res *r, const char *what, int y, int D, int O, int S) {
    if (!r->nfail) snprintf(r->fail, sizeof r->fail, "%s y=%d D=%d O=%d S=%d", what, y, D, O, S);
    r->nfail++;
}

static int less_frac(ll a, ll b, ll c, ll d) { return a * d < c * b; } /* a/b < c/d, b, d > 0 */

static void do_rule(Res *r, int *f, int *h, int *fp, int *hp, int *mpt, int *bkt) {
    int n = N, full = FULL, k = K;
    const ll *a = r->a;
    if (rule(n, a, f)) { addfail(r, "non-generic", -1, 0, 0, 0); return; }
    h_of(n, f, h);
    int dominant = 0, lmax = 0;
    for (int y = 0; y < n; y++) {
        int x = (y + n - 1) % n, z = (y + 1) % n;
        if (a[y] > a[x] + a[z]) dominant = 1;
        if (a[y] > a[x] && a[y] > a[z]) lmax |= 1 << y;
    }
    r->mun = -1; r->mud = 1; r->omnum = -1; r->omden = 1; r->npat = 0; r->omn = 0; r->nover = 0;
    long inn[MAXN], out[MAXN];
    for (int D = 0; D <= full; D++) {
        int rest = full & ~D, O = rest;
        while (1) {
            int R = D | O, oind = (O & rot(O, n, full)) == 0;
            ll tot = 0, ns = 0;
            memset(inn, 0, sizeof inn); memset(out, 0, sizeof out);
            int S = O;
            while (1) {
                int A = D | S, B = D | (O & ~S), Km = h[A] & h[B] & R, Kr = rot(Km, n, full);
                tot += __builtin_popcount(Km); ns++;
                if (oind && (Km & Kr)) addfail(r, "I", -1, D, O, S);
                int bi = Km & Kr, bo = ~(Km | Kr) & full;
                while (bi) { inn[__builtin_ctz(bi)]++; bi &= bi - 1; }
                while (bo) { out[__builtin_ctz(bo)]++; bo &= bo - 1; }
                if (!S) break;
                S = (S - 1) & O;
            }
            if (ns != 1LL << __builtin_popcount(O)) addfail(r, "count", -1, D, O, 0);
            r->npat++;
            if (less_frac(r->mun, r->mud, tot, ns)) { r->mun = tot; r->mud = ns; }
            if (tot > (ll)k * ns) {
                if (!r->nover || less_frac(r->ovn, r->ovd, tot, ns)) { r->ovn = tot; r->ovd = ns; r->ovD = D; r->ovO = O; }
                r->nover++;
            }
            if (!dominant && R == full && !(D & lmax) && !oind) {
                r->omn++;
                if (less_frac(r->omnum, r->omden, tot, ns)) { r->omnum = tot; r->omden = ns; }
            }
            for (int v = 0; v < n; v++) if (inn[v] > out[v]) { addfail(r, "E", v, D, O, 0); break; }
            if (!O) break;
            O = (O - 1) & rest;
        }
    }
    ll g = gcdll(r->mun, r->mud); if (g) { r->mun /= g; r->mud /= g; }
    g = gcdll(r->omnum, r->omden); if (g) { r->omnum /= g; r->omden /= g; }
    /* folds */
    for (int y = 0; y < n; y++) {
        int x = (y + n - 1) % n, z = (y + 1) % n, bx = 1 << x, by = 1 << y, bz = 1 << z;
        if (a[y] > a[x] + a[z]) {
            for (int Y = 0; Y <= full; Y++) {
                if (!(h[Y] & by)) addfail(r, "D-h", y, Y, 0, 0);
                if ((Y & by) && (!(f[Y] & by) || (h[Y] & (bx | bz)))) addfail(r, "D", y, Y, 0, 0);
            }
            continue;
        }
        if (!(a[y] > a[x] && a[y] > a[z])) continue;
        int m = n - 2, path[MAXN];
        ll ap[MAXN];
        for (int i = 0; i < n - 3; i++) path[i] = (z + 1 + i) % n;
        ap[0] = a[x] + a[z] - a[y];
        for (int i = 0; i < n - 3; i++) ap[i + 1] = a[path[i]];
        if (!(ap[0] > 0 && ap[0] < a[x] && ap[0] < a[z])) { addfail(r, "F1-weight", y, 0, 0, 0); continue; }
        if (rule(m, ap, fp)) { addfail(r, "F1-generic", y, 0, 0, 0); continue; }
        h_of(m, fp, hp);
        for (int Y = 0; Y <= full; Y++) {
            int mm = 0;
            for (int i = 0; i < n - 3; i++) if (Y >> path[i] & 1) mm |= 1 << (i + 1);
            if ((Y & bx) && (Y & bz)) mm |= 1;
            mpt[Y] = mm;
        }
        for (int mm = 0; mm < 1 << m; mm++) {
            int b = 0;
            for (int i = 1; i < m; i++) if (mm >> i & 1) b |= 1 << path[i - 1];
            bkt[mm] = b;
        }
        int xyz = bx | by | bz;
        for (int Y = 0; Y <= full; Y++) {
            if (!(Y & by)) continue;
            int W = hp[mpt[Y & ~xyz]] & 1, hy = h[Y], ok = 1;
            ok &= (hy & ~xyz) == bkt[hp[mpt[Y]] & ~1];
            ok &= (!!(hy & bx)) == ((!!(Y & bz)) && W);
            ok &= (!!(hy & bz)) == ((!!(Y & bx)) && W);
            ok &= (!!(hy & by)) == !((Y & bx) && (Y & bz) && W);
            if (!ok) addfail(r, "F2", y, Y, 0, 0);
        }
        for (int D = 0; D <= full; D++) {
            if (!(D & by)) continue;
            int rest = full & ~D, O = rest;
            while (1) {
                int R = D | O, S = O;
                while (1) {
                    int A = D | S, B = D | (O & ~S), Km = h[A] & h[B] & R;
                    int Ap = mpt[A], Bp = mpt[B], Kp = hp[Ap] & hp[Bp] & (Ap | Bp);
                    if ((Km & ~xyz) != bkt[Kp & ~1] || __builtin_popcount(Km) > 1 + __builtin_popcount(Kp))
                        addfail(r, "F", y, D, O, S);
                    if (!S) break;
                    S = (S - 1) & O;
                }
                if (!O) break;
                O = (O - 1) & rest;
            }
        }
    }
}

static void *worker(void *arg) {
    (void)arg;
    int sz = 1 << N;
    int *f = malloc(sz * sizeof(int)), *h = malloc(sz * sizeof(int)), *fp = malloc(sz * sizeof(int));
    int *hp = malloc(sz * sizeof(int)), *mpt = malloc(sz * sizeof(int)), *bkt = malloc(sz * sizeof(int));
    while (1) {
        int i = __sync_fetch_and_add(&next_i, 1);
        if (i >= NR) break;
        do_rule(&res[i], f, h, fp, hp, mpt, bkt);
    }
    free(f); free(h); free(fp); free(hp); free(mpt); free(bkt);
    return NULL;
}

static uint64_t fnv(uint64_t hsh, const char *s) {
    for (; *s; s++) { hsh ^= (unsigned char)*s; hsh *= 1099511628211ULL; }
    return hsh;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: split_full N [--jobs J] [--expect-fail M] < weights\n"); return 2; }
    N = atoi(argv[1]);
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "--jobs") && i + 1 < argc) JOBS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--expect-fail") && i + 1 < argc) EXPECT = atoi(argv[++i]);
        else { fprintf(stderr, "unknown argument %s\n", argv[i]); return 2; }
    }
    if (N < 5 || N % 2 == 0 || N > MAXN) { fprintf(stderr, "N must be odd, 5..%d\n", MAXN); return 2; }
    K = (N - 1) / 2; FULL = (1 << N) - 1;
    int cap = 1024; NR = 0; res = calloc(cap, sizeof(Res));
    int idx;
    while (scanf("%d", &idx) == 1) {
        if (NR == cap) { cap *= 2; res = realloc(res, cap * sizeof(Res)); memset(res + NR, 0, (cap - NR) * sizeof(Res)); }
        res[NR].idx = idx;
        for (int v = 0; v < N; v++) if (scanf("%lld", &res[NR].a[v]) != 1) { fprintf(stderr, "short line\n"); return 2; }
        NR++;
    }
    printf("split_full n=%d k=%d: %d weight vectors, every pattern, every split, every lemma\n", N, K, NR);
    pthread_t th[64];
    if (JOBS < 1) JOBS = 1;
    if (JOBS > 64) JOBS = 64;
    for (int j = 0; j < JOBS; j++) pthread_create(&th[j], NULL, worker, NULL);
    for (int j = 0; j < JOBS; j++) pthread_join(th[j], NULL);
    uint64_t dg = 1469598103934665603ULL;
    long npat = 0, omp = 0, omrules = 0, omtight = 0, bad = 0, nover = 0;
    ll wn = -1, wd = 1, on = -1, od = 1;
    char line[256];
    for (int i = 0; i < NR; i++) {
        Res *r = &res[i];
        if (r->nfail) {
            bad++;
            printf("rule %d: LEMMA FAILURE (%ld) first: %s\n", r->idx, r->nfail, r->fail);
            continue;
        }
        snprintf(line, sizeof line, "%d %lld/%lld %ld %ld %lld/%lld\n", r->idx, r->mun, r->mud, r->npat, r->omn, r->omnum, r->omden);
        dg = fnv(dg, line);
        npat += r->npat;
        if (less_frac(wn, wd, r->mun, r->mud)) { wn = r->mun; wd = r->mud; }
        if (r->omn) {
            omrules++; omp += r->omn;
            if (less_frac(on, od, r->omnum, r->omden)) { on = r->omnum; od = r->omden; }
            if (r->omnum == (ll)K * r->omden) omtight++;
        }
        if (r->nover) {
            nover++;
            ll g = gcdll(r->ovn, r->ovd);
            printf("rule %d: mu > k at %d patterns, max %lld/%lld at D=%d O=%d\n", r->idx, r->nover, r->ovn / g, r->ovd / g, r->ovD, r->ovO);
        }
    }
    printf("%d rules, %ld patterns; max mu %lld/%lld; case Omega: %ld patterns in %ld rules, max mu there %lld/%lld,"
           " %ld rules attain mu = k there\n", NR, npat, wn, wd, omp, omrules, on, od, omtight);
    printf("digest fnv1a64 %016llx over %d rules\n", (unsigned long long)dg, NR);
    int ok = bad == 0 && nover == EXPECT;
    printf("rules with mu > k: %ld (expected %d); rules with a lemma failure: %ld; %s\n", nover, EXPECT, bad, ok ? "OK" : "FAIL");
    return ok ? 0 : 1;
}
