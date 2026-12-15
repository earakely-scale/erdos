/* Integer split sums on odd cycles. Called by search.py, one rule at a time. */
#include <stdint.h>
#include <string.h>

enum { MAX_N = 15, CAPACITY = 1 << MAX_N };
static uint16_t first_edge[CAPACITY], chosen[CAPACITY], pivots[CAPACITY];
static int sums[CAPACITY];

static unsigned cycle_edges(unsigned vertices, int n) {
    return vertices & ((vertices >> 1) | ((vertices & 1u) << (n - 1)));
}

static int permutation(int n, const int *order) {
    unsigned seen = 0;
    for (int i = 0; i < n; ++i) {
        if (order[i] < 0 || order[i] >= n || (seen & (1u << order[i]))) return 0;
        seen |= 1u << order[i];
    }
    return 1;
}

static void prepare(int n, const int *edges, const int *vertices) {
    unsigned full = (1u << n) - 1, suffix = 0;
    /* first_edge[M] stores the endpoints of the first listed edge in M.
       Adding j to any subset of its lower-priority suffix makes j first. */
    for (int i = n - 1; i >= 0; --i) {
        int j = edges[i];
        unsigned bit = 1u << j;
        unsigned endpoints = bit | (1u << ((j + 1) % n));
        for (unsigned s = suffix; ; s = (s - 1) & suffix) {
            first_edge[s | bit] = endpoints;
            if (!s) break;
        }
        suffix |= bit;
    }
    for (unsigned y = 0; y <= full; ++y) {
        chosen[y] = first_edge[cycle_edges(y, n)];
        if (vertices && y && !chosen[y]) {
            for (int j = 0; j < n; ++j) {
                unsigned bit = 1u << vertices[j];
                if (y & bit) {
                    chosen[y] = bit;
                    break;
                }
            }
        }
    }
    for (unsigned y = 0; y <= full; ++y) {
        unsigned mask = chosen[y];
        if (vertices || mask) {
            for (unsigned missing = full ^ y; missing; missing &= missing - 1) {
                unsigned bit = missing & -missing;
                mask |= chosen[y | bit] & bit;
            }
        }
        /* In bound mode an edgeless side contributes in add_edgeless below. */
        pivots[y] = mask;
    }
}

/* An edge is dominated at I if a higher-priority edge lies in I together
   with its endpoints. For v in I, the two comparisons below are necessary
   to avoid dominance on the two edges just beyond v. The remaining test
   (in s7_score) concerns edges lying entirely in I. See S7search.md. */
static unsigned undominated_vertices(int n, const int *edges) {
    int rank[MAX_N];
    unsigned allowed = 0;
    for (int i = 0; i < n; ++i) rank[edges[i]] = i;
    for (int v = 0; v < n; ++v) {
        if (rank[(v + n - 2) % n] < rank[(v + n - 1) % n] &&
            rank[(v + 1) % n] < rank[v]) allowed |= 1u << v;
    }
    return allowed;
}

static void add_edgeless(unsigned full, unsigned allowed) {
    for (unsigned y = 0; y <= full; ++y) {
        if (chosen[y]) continue;
        unsigned subset = y & allowed;
        for (unsigned both = subset; ; both = (both - 1) & subset) {
            unsigned other = full ^ (y ^ both);
            /* For X=y edgeless, X' is edged. Count the bound in each orientation. */
            int term = ((y & pivots[other]) != 0)
                     + __builtin_popcount(chosen[other] & (full ^ y));
            sums[both] += 2 * term;
            if (!both) break;
        }
    }
}

/* totals, if requested, receives raw split sums. summary gives the largest
   and next strictly smaller averages in units of 1/2^n, the multiplicity of
   the largest, and its smallest maximizing I (as a vertex mask). */
int s7_score(int n, const int *edges, const int *vertices, int off_top, int residual,
             int *totals, int *summary) {
    if (n < 5 || n > MAX_N || !(n & 1) || !permutation(n, edges) ||
        (vertices && !permutation(n, vertices)) || (off_top && edges[0] != 0) ||
        (residual && !off_top)) return -1;
    unsigned full = (1u << n) - 1, step = off_top ? 4 : 1;
    unsigned allowed = off_top ? full ^ 3u : full;
    if (residual) allowed &= undominated_vertices(n, edges);
    unsigned flanks = (1u << 2) | (1u << (n - 1));
    int flanks_first = (edges[1] == 1 && edges[2] == n - 1) ||
                       (edges[1] == n - 1 && edges[2] == 1);
    prepare(n, edges, vertices);
    memset(sums, 0, (full + 1) * sizeof(*sums));
    if (!vertices) add_edgeless(full, allowed);

    int peak = -1, runner = -1, count = 0, witness = 0;
    for (unsigned both = 0; both <= full; both += step) {
        if (residual && ((both & ~allowed) ||
                         (cycle_edges(both, n) & ~(1u << edges[n - 1])) ||
                         (flanks_first && (both & flanks) == flanks))) {
            sums[both] = 0;
            continue;
        }
        unsigned diff = full ^ both;
        if (diff) {
            /* Pair complementary splits by keeping the lowest bit of D out of S. */
            unsigned free_bits = diff & (diff - 1);
            int half = 0;
            for (unsigned s = free_bits; ; s = (s - 1) & free_bits) {
                half += __builtin_popcount(pivots[both | s] & pivots[full ^ s]);
                if (!s) break;
            }
            sums[both] += 2 * half;
        } else {
            sums[both] += __builtin_popcount(pivots[full]);
        }
        int scaled = sums[both] << __builtin_popcount(both);
        if (scaled > peak) {
            runner = peak;
            peak = scaled;
            count = 1;
            witness = both;
        } else if (scaled == peak) {
            ++count;
        } else if (scaled > runner) {
            runner = scaled;
        }
    }
    if (totals) memcpy(totals, sums, (full + 1) * sizeof(*sums));
    summary[0] = peak;
    summary[1] = runner;
    summary[2] = count;
    summary[3] = witness;
    return 0;
}
