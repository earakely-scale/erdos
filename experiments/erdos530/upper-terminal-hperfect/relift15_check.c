/* Direct check in Z of a re-lifted witness (REACHDENSE15): reads sorted integers (one per line), the extra
   mark y, and the core sites X. Checks: all in [1, M]; none in X; the marks listed are present; and that
   y is in no Sidon conflict: no a, b in S (a, b, c in S, c = y + a - b) and no 2y = b + c, b != c.
   The rest of S is a one-lift-per-residue lift of a Bose image, Sidon by REACHDENSE2 Lemma 2; this is
   checked here only in its hypothesis that the residues mod N are distinct (membership of each residue in
   the image is the construction, and the Bfile is checked by relift15.betas).  Cost ~|S|^2/2 hash probes.
   Usage: ./relift15_check witness.txt y Xfile N M mark ... (the marks that must be in S) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define HB 22
#define HS (1u << HB)
static int64_t tab[HS];
static int has(int64_t x) {
  uint64_t h = ((uint64_t)x * 0x9E3779B97F4A7C15ull) >> (64 - HB);
  while (tab[h]) { if (tab[h] == x) return 1; h = (h + 1) & (HS - 1); }
  return 0;
}
static void put(int64_t x) {
  uint64_t h = ((uint64_t)x * 0x9E3779B97F4A7C15ull) >> (64 - HB);
  while (tab[h]) { if (tab[h] == x) { fprintf(stderr, "duplicate %lld\n", (long long)x); exit(2); } h = (h + 1) & (HS - 1); }
  tab[h] = x;
}
int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage\n"); return 1; }
  FILE *f = fopen(argv[1], "r");
  int64_t y = atoll(argv[2]), N = atoll(argv[4]), M = atoll(argv[5]);
  int64_t *S = malloc(sizeof(int64_t) * 500000), x; long n = 0;
  while (fscanf(f, "%lld", (long long *)&x) == 1) { if (x < 1 || x > M) { printf("out of range %lld\n", (long long)x); return 3; } S[n++] = x; put(x); }
  fclose(f);
  for (long i = 1; i < n; i++) if (S[i] <= S[i - 1]) { printf("not sorted\n"); return 3; }
  FILE *g = fopen(argv[3], "r"); long nx = 0;
  while (fscanf(g, "%lld", (long long *)&x) == 1) { nx++; if (has(x)) { printf("core site %lld in S\n", (long long)x); return 4; } }
  fclose(g);
  for (int k = 6; k < argc; k++) if (!has(atoll(argv[k]))) { printf("mark %s missing\n", argv[k]); return 5; }
  /* residues distinct mod N, except y (whose residue is y) must differ from all others too */
  memset(tab, 0, sizeof tab);
  for (long i = 0; i < n; i++) put(S[i] % N);
  memset(tab, 0, sizeof tab);
  for (long i = 0; i < n; i++) put(S[i]);
  long bad = 0;
  if (!has(y)) { printf("y missing\n"); return 5; }
  for (long i = 0; i < n; i++) { int64_t c = 2 * y - S[i]; if (c != S[i] && c != y && has(c)) bad++; }
  #pragma omp parallel for schedule(dynamic, 256) reduction(+:bad)
  for (long i = 0; i < n; i++) {
    int64_t a = S[i]; if (a == y) continue;
    int64_t base = y + a;
    for (long j = 0; j < n; j++) { int64_t c = base - S[j]; if (c < 1) break; if (S[j] != a && S[j] != y && c != a && c != y && has(c)) bad++; }
  }
  printf("|S|=%ld |X|=%ld y=%lld: y-conflicts in Z %ld -> %s\n", n, nx, (long long)y, bad, bad ? "FAIL" : "OK (y Sidon-free with S)");
  return bad != 0;
}
