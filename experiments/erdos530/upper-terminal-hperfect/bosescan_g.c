/* bosescan_g.c -- REACHDENSE7 (P9aa): like bosescan.c (REACHDENSE5) but for a NON-unit pair, g = gcd(y_b-y_a, N) > 1.
   For each (s,s') in B x B with s = s' mod g, s != s', it tries all g solutions u of u(y_b-y_a) = s'-s mod N and keeps unit u.
   Original bosescan.c header follows.
   bosescan.c -- REACHDENSE5 (P9v): scan Bose-Chowla images cB+v (mod N=q^2-1) through a fixed mark pair.
   C99 + stdlib only.  Build: gcc -O2 -std=c99 -o bosescan bosescan.c
   Usage: bosescan q a b i0 i1 y1 ... y8 [Bfile]   (Bfile: write the sorted set B, one per line)
     q prime with q^2-1 smooth (all prime factors found by trial division, Pohlig-Hellman digits by search),
     marks y1..y8 (each < N), fixed pair (a,b) 0-based with y_b-y_a a unit mod N,
     scans s = B[i] for i in [i0,i1) and every s' = B[j], j != i.
   For each (s,s'): u = (s'-s)/(y_b-y_a), image = {x : u(x - y_a) + s in B} = c B + v with c = 1/u.
   Mark y is in the image iff s + u (y - y_a) in B.  Prints every image with >= 4 marks (u a unit) and the
   number of (s,s') scanned, per chunk of i (chunks end at multiples of 4096, flushed, so a slice can resume
   at any multiple of 4096); an image with exactly 3 marks is counted (cnt3), not printed. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static u64 Q, N;
static u64 A_, B_; /* t^2 = A t + B */
typedef struct { u64 a0, a1; } el; /* a0 + a1 t */
static el mul(el x, el y) {
  u64 c0 = (x.a0 * y.a0) % Q, c1 = (x.a0 * y.a1 + x.a1 * y.a0) % Q, c2 = (x.a1 * y.a1) % Q;
  el r; r.a0 = (c0 + c2 * B_) % Q; r.a1 = (c1 + c2 * A_) % Q; return r;
}
static el pw(el x, u64 e) { el r = {1, 0}; while (e) { if (e & 1) r = mul(r, x); x = mul(x, x); e >>= 1; } return r; }
static int eq(el x, el y) { return x.a0 == y.a0 && x.a1 == y.a1; }
static u64 P[64]; static int E[64], np;
static u64 mulmod(u64 a, u64 b) { return (u64)((u128)a * b % N); }
static u64 egcd_inv(u64 a, u64 m) { /* inverse of a mod m, 0 if none */
  long long t = 0, nt = 1; u64 r = m, nr = a % m;
  while (nr) { u64 qq = r / nr, tmp = r - qq * nr; long long tt = t - (long long)qq * nt; t = nt; nt = tt; r = nr; nr = tmp; }
  if (r != 1) return 0;
  return t < 0 ? (u64)(t + (long long)m) : (u64)t;
}
static u64 dlog(el g, el h) { /* Pohlig-Hellman, g of order N */
  u64 x = 0, mod = 1;
  for (int k = 0; k < np; k++) {
    u64 p = P[k], pe = 1; for (int e = 0; e < E[k]; e++) pe *= p;
    el gg = pw(g, N / pe), hh = pw(h, N / pe), gam = pw(gg, pe / p);
    u64 xk = 0, pk = 1;
    for (int e = 0; e < E[k]; e++) {
      /* hk = (hh * gg^-xk)^(pe/p^{e+1}) */
      el ginv = pw(gg, pe - (xk % pe)); el t = mul(hh, ginv); t = pw(t, pe / (pk * p));
      el cur = {1, 0}; u64 d = 0; while (!eq(cur, t)) { cur = mul(cur, gam); d++; if (d > p) { fprintf(stderr, "dlog fail\n"); exit(1); } }
      xk += d * pk; pk *= p;
    }
    /* CRT x mod mod, xk mod pe */
    u64 inv = egcd_inv(mod % pe, pe); u64 tt = ((xk + pe - x % pe) % pe) * inv % pe;
    x = x + mod * tt; mod *= pe;
  }
  return x % N;
}
static u64 *Bs; static u64 nB;
static int cmpu(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return x < y ? -1 : x > y; }
static int inB(u64 x) { u64 lo = 0, hi = nB; while (lo < hi) { u64 mid = (lo + hi) / 2; if (Bs[mid] < x) lo = mid + 1; else hi = mid; } return lo < nB && Bs[lo] == x; }
#define FB 25
#define CH 4096
static unsigned char *filt;
int main(int argc, char **argv) {
  if (argc != 14 && argc != 15) { fprintf(stderr, "usage\n"); return 2; }
  Q = strtoull(argv[1], 0, 10); int a = atoi(argv[2]), b = atoi(argv[3]);
  u64 i0 = strtoull(argv[4], 0, 10), i1 = strtoull(argv[5], 0, 10); u64 y[8];
  for (int k = 0; k < 8; k++) y[k] = strtoull(argv[6 + k], 0, 10);
  N = Q * Q - 1;
  { u64 n = N; np = 0; for (u64 p = 2; p * p <= n; p++) if (n % p == 0) { P[np] = p; E[np] = 0; while (n % p == 0) { n /= p; E[np]++; } np++; }
    if (n > 1) { P[np] = n; E[np] = 1; np++; }
    for (int k = 0; k < np; k++) if (P[k] > 100000) { fprintf(stderr, "N not smooth\n"); return 1; } }
  for (int k = 0; k < 8; k++) if (y[k] >= N) { fprintf(stderr, "mark >= N\n"); return 1; }
  /* primitive t: smallest (A,B) in lexicographic order with t^2 = A t + B irreducible and t of order N */
  el t = {0, 1}; int found = 0;
  for (A_ = 0; A_ < Q; A_++) for (B_ = 1; B_ < Q; B_++) {
    /* irreducible iff x^2 - A x - B has no root: disc A^2+4B nonsquare */
    u64 disc = (A_ * A_ + 4 * B_) % Q; u64 r = 1, bb = disc, e = (Q - 1) / 2; while (e) { if (e & 1) r = r * bb % Q; bb = bb * bb % Q; e >>= 1; }
    if (r != Q - 1) continue;
    el one = {1, 0}; int ok = 1; for (int k = 0; k < np && ok; k++) if (eq(pw(t, N / P[k]), one)) ok = 0;
    if (ok) { found = 1; goto done; }
  }
done:
  if (!found) return 1;
  printf("q=%llu N=%llu t^2=%llu*t+%llu primes:", Q, N, A_, B_); for (int k = 0; k < np; k++) printf(" %llu^%d", P[k], E[k]); printf("\n");
  nB = Q; Bs = malloc(nB * sizeof(u64));
  for (u64 c = 0; c < Q; c++) { el h = {c, 1}; u64 L = dlog(t, h); if (!eq(pw(t, L), h)) { fprintf(stderr, "log check fail\n"); return 1; } Bs[c] = L; }
  qsort(Bs, nB, sizeof(u64), cmpu);
  { u64 h = 0; for (u64 k = 0; k < nB; k++) h = h * 1000003ULL + Bs[k]; printf("|B|=%llu min=%llu max=%llu hash=%llu\n", nB, Bs[0], Bs[nB - 1], h); }
  if (argc == 15) { FILE *fo = fopen(argv[14], "w"); for (u64 k = 0; k < nB; k++) fprintf(fo, "%llu\n", Bs[k]); fclose(fo); }
  filt = calloc((size_t)1 << (FB - 3), 1);
  for (u64 k = 0; k < nB; k++) { u64 h = Bs[k] & ((1ULL << FB) - 1); filt[h >> 3] |= 1 << (h & 7); }
  u64 d = (y[b] + N - y[a]) % N;
  u64 g = d; { u64 x = N, z; while (x) { z = g % x; g = x; x = z; } } /* g = gcd(d, N) */
  u64 Ng = N / g, D = egcd_inv((d / g) % Ng, Ng); if (Ng > 1 && !D) { fprintf(stderr, "d/g not invertible mod N/g\n"); return 1; }
  printf("pair (%d,%d) d=%llu g=%llu\n", a, b, d, g);
  int oth[6], no = 0; for (int k = 0; k < 8; k++) if (k != a && k != b) oth[no++] = k;
  u64 R[6], S[6]; /* R_k = D*e_k mod N, S_k = (N/g)*e_k mod N, e_k = y_k - y_a */
  for (int k = 0; k < 6; k++) { u64 e = (y[oth[k]] + N - y[a]) % N; R[k] = mulmod(D, e); S[k] = mulmod(Ng, e); }
  /* residue classes of B mod g: idx sorted by (B mod g, B) */
  u64 *cls = malloc(nB * sizeof(u64)), *cstart = calloc(g + 1, sizeof(u64));
  for (u64 k = 0; k < nB; k++) cstart[Bs[k] % g + 1]++;
  for (u64 r = 0; r < g; r++) cstart[r + 1] += cstart[r];
  { u64 *fill = malloc(g * sizeof(u64)); for (u64 r = 0; r < g; r++) fill[r] = cstart[r]; for (u64 k = 0; k < nB; k++) cls[fill[Bs[k] % g]++] = k; free(fill); }
  u64 expect = 0; for (u64 r = 0; r < g; r++) { u64 m = cstart[r + 1] - cstart[r]; expect += m * (m ? m - 1 : 0); }
  printf("same-residue ordered pairs (s,s') total %llu, lifts per pair %llu\n", expect, g);
  u64 *T = malloc(6 * nB * sizeof(u64)); /* T[k*nB+j] = floor(B[j]/g) * R_k mod N */
  for (int k = 0; k < 6; k++) for (u64 j = 0; j < nB; j++) T[k * nB + j] = mulmod((Bs[j] / g) % N, R[k]);
  u64 scanned = 0, cnt3 = 0, cnt4 = 0; int best = 2;
  u64 c3a = 0, c4a = 0, sca = 0, ca = i0; int besta = 2;
  for (u64 i = i0; i < i1 && i < nB; i++) {
    if (i > ca && i % CH == 0) {
      printf("chunk i in [%llu,%llu): pairs %llu, 3 marks %llu, >=4 marks %llu, max %d\n", ca, i, scanned - sca, cnt3 - c3a, cnt4 - c4a, besta);
      fflush(stdout); ca = i; sca = scanned; c3a = cnt3; c4a = cnt4; besta = 2;
    }
    u64 s = Bs[i], r = s % g;
    for (u64 l = 0; l < g; l++) {
      /* u = w*D + l*N/g with w = (s'-s)/g = floor(s'/g) - floor(s/g); mark x_k = s + u e_k = s - T[k][i] + T[k][j] + l*S_k */
      u64 base[6]; for (int k = 0; k < 6; k++) base[k] = (s + N - T[k * nB + i] + mulmod(l, S[k])) % N;
      for (u64 jj = cstart[r]; jj < cstart[r + 1]; jj++) {
        u64 j = cls[jj]; if (j == i) continue;
        int hits = 0, miss = 0;
        for (int k = 0; k < 6; k++) {
          u64 x = base[k] + T[k * nB + j]; if (x >= N) x -= N;
          u64 h = x & ((1ULL << FB) - 1);
          if ((filt[h >> 3] >> (h & 7)) & 1 && inB(x)) hits++; else if (++miss > 4) break;
        }
        if (hits >= 1) {
          long long w = (long long)(Bs[j] / g) - (long long)(s / g);
          u64 wm = w < 0 ? (u64)(w + (long long)N) : (u64)w;
          u64 u = (mulmod(wm, D) + mulmod(l, Ng)) % N;
          if (mulmod(u, d) != (Bs[j] + N - s) % N) { fprintf(stderr, "lift check fail\n"); return 1; }
          if (!egcd_inv(u, N)) continue;
          int full = 0, mk[8]; mk[a] = mk[b] = 1;
          for (int k = 0; k < 6; k++) { u64 x = (s + mulmod(u, (y[oth[k]] + N - y[a]) % N)) % N; mk[oth[k]] = inB(x); full += mk[oth[k]]; }
          if (full + 2 == 3) cnt3++;
          if (full + 2 > best) best = full + 2;
          if (full + 2 > besta) besta = full + 2;
          if (full + 2 >= 4) {
            cnt4++; u64 c = egcd_inv(u, N), v = (y[a] + N - mulmod(c, s)) % N;
            printf("WITNESS marks=%d s=%llu s'=%llu u=%llu c=%llu v=%llu marks_in:", full + 2, s, Bs[j], u, c, v);
            for (int k = 0; k < 8; k++) if (mk[k]) printf(" %d", k);
            printf("\n"); fflush(stdout);
          }
        }
      }
    }
    scanned += cstart[r + 1] - cstart[r] - 1;
  }
  { u64 e = i1 < nB ? i1 : nB; if (e > ca) printf("chunk i in [%llu,%llu): pairs %llu, 3 marks %llu, >=4 marks %llu, max %d\n", ca, e, scanned - sca, cnt3 - c3a, cnt4 - c4a, besta); }
  printf("slice i in [%llu,%llu): pairs scanned %llu, images with 3 marks %llu, with >=4 marks %llu, max marks %d\n", i0, i1 < nB ? i1 : nB, scanned, cnt3, cnt4, best);
  return 0;
}
