/* Append every n-cycle clause of K_m (all three colours) to a cube's base CNF.
 *
 * Usage: full_cycles n m base.cnf star > out.cnf
 *   base.cnf: written by `cegar.py --dump-base` (edge-colour variables 3*idx(u,v)+c+1,
 *             idx = row-major index of u < v, plus auxiliary variables);
 *   star:     m-1 digits, the fixed colour of edge {0, j}, j = 1..m-1.
 * A clause "not all edges of C coloured c" is dropped when C passes through vertex 0
 * and its two star edges do not both have colour c (it is then already satisfied).
 * Cycles are enumerated once each: smallest vertex first, second vertex < last vertex.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, m, star[64], path[64], used[64];
static long long count;
static FILE *out;
static int emit;

static int var(int u, int v, int c) {
    if (u > v) { int t = u; u = v; v = t; }
    int idx = u * (2 * m - u - 1) / 2 + (v - u - 1);
    return 3 * idx + c + 1;
}

static void cycle_found(void) {
    for (int c = 0; c < 3; c++) {
        if (path[0] == 0 && !(star[path[1]] == c && star[path[n - 1]] == c)) continue;
        count++;
        if (!emit) continue;
        for (int i = 0; i < n; i++)
            fprintf(out, "%d ", -var(path[i], path[(i + 1) % n], c));
        fputs("0\n", out);
    }
}

static void dfs(int depth) {
    int s = path[0], last = path[depth - 1];
    if (depth == n) {
        if (path[1] < last) cycle_found();
        return;
    }
    for (int v = s + 1; v < m; v++) {
        if (used[v]) continue;
        used[v] = 1; path[depth] = v;
        dfs(depth + 1);
        used[v] = 0;
    }
    (void)last;
}

static void enumerate(void) {
    count = 0;
    for (int s = 0; s < m; s++) {
        memset(used, 0, sizeof used);
        used[s] = 1; path[0] = s;
        dfs(1);
    }
}

int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: %s n m base.cnf star\n", argv[0]); return 2; }
    n = atoi(argv[1]); m = atoi(argv[2]);
    if ((int)strlen(argv[4]) != m - 1) { fprintf(stderr, "star must have m-1 digits\n"); return 2; }
    star[0] = -1;
    for (int j = 1; j < m; j++) star[j] = argv[4][j - 1] - '0';
    out = stdout;
    emit = 0; enumerate();
    long long ncyc = count;
    FILE *b = fopen(argv[3], "r");
    if (!b) { perror("base"); return 2; }
    long long nv, nc;
    if (fscanf(b, "p cnf %lld %lld\n", &nv, &nc) != 2) { fprintf(stderr, "bad header\n"); return 2; }
    fprintf(out, "p cnf %lld %lld\n", nv, nc + ncyc);
    char buf[1 << 16];
    size_t k;
    while ((k = fread(buf, 1, sizeof buf, b)) > 0) fwrite(buf, 1, k, out);
    fclose(b);
    emit = 1; enumerate();
    fprintf(stderr, "n=%d m=%d: %lld cycle clauses appended to %lld base clauses\n", n, m, ncyc, nc);
    return 0;
}
