/* Exhaustive edge-priority search for full-support split averages (S7graphs.md).
   The Python driver supplies representatives of (intersection, first edge).
   All bounds, comparisons, and counts of covered orders are integer-exact. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef NDEBUG
#error "This checker requires assertions"
#endif

enum { MAX_N = 11, SIZE = 1 << MAX_N, MAX_M = 20 }; /* 20! < 2^64 */
typedef uint16_t Mask;

static int n, m, size, full, edge[MAX_M], adj[MAX_N];
static int contained[SIZE], outside[SIZE], endpoints[SIZE], pc[SIZE];
static int one_side[SIZE][SIZE];
static uint64_t factorial[MAX_M + 1], nodes;
/* Covered edge lists can exceed 2^64 summed over patterns (n = 11, m = 19). */
static unsigned __int128 covered;

static int first_bit(int mask) { return __builtin_ctz((unsigned)mask); }

static void init_graph(void) {
    size = 1 << n;
    full = size - 1;
    for (int i = 0; i < n; ++i) {
        assert(adj[i] >= 0 && adj[i] <= full && !(adj[i] & (1 << i)));
        for (int j = i + 1; j < n; ++j) {
            assert(((adj[i] >> j) & 1) == ((adj[j] >> i) & 1));
            if (adj[i] & (1 << j)) {
                assert(m < MAX_M);
                edge[m++] = (1 << i) | (1 << j);
            }
        }
    }
    assert(m > 0);
    factorial[0] = 1;
    for (int k = 1; k <= m; ++k) factorial[k] = k * factorial[k - 1];
    for (int x = 0; x < size; ++x) {
        pc[x] = __builtin_popcount((unsigned)x);
        for (int j = 0; j < m; ++j) {
            if ((edge[j] & x) == edge[j]) {
                contained[x] |= 1 << j;
                endpoints[x] |= edge[j];
            } else if (edge[j] & x) {
                outside[x] |= edge[j] & ~x;
            }
        }
    }
    /* For unresolved x with an edge and a given possible pivot mask p of
       the other side, maximize |p intersect (e union outside[x])| over e in x. */
    for (int x = 0; x < size; ++x) {
        for (int p = 0; p < size; ++p) {
            int inside = contained[x & p] ? 2 : !!(p & endpoints[x]);
            one_side[x][p] = pc[p & outside[x]] + inside;
        }
    }
}

/* Exterior vertices joined to x by an edge of the set used (computed on demand;
   the former table indexed by every edge subset needs 2^m * 2^n entries). */
static int prefix_neighbors(int used, int x) {
    int other = 0;
    for (; used; used &= used - 1) {
        int e = edge[first_bit(used)];
        if (e & x) other |= e & ~x;
    }
    return other;
}

static void print_u128(unsigned __int128 value) {
    char digits[40];
    int k = 0;
    do {
        digits[k++] = (char)('0' + (int)(value % 10));
        value /= 10;
    } while (value);
    while (k) putchar(digits[--k]);
}

/* x is edgeless, y has an edge, and p is either its exact pivot mask or
   an upper mask whose intersection with y is the candidate winning edge. */
static int singleton_bound(int x, int y, int p) {
    return !!(x & p) + pc[p & y & ~x];
}

/* px or py = 0 means that the current edge prefix has yet to hit that set. */
static int split_bound(int x, int y, int px, int py) {
    if (!contained[x] || !contained[y]) {
        assert(contained[x] || contained[y]); /* full support and non-bipartiteness */
        if (!contained[y]) return split_bound(y, x, py, px);
        if (py) return singleton_bound(x, y, py);
        int best = 0;
        for (int es = contained[y]; es; es &= es - 1) {
            int p = edge[first_bit(es)] | outside[y];
            int value = singleton_bound(x, y, p);
            if (value > best) best = value;
        }
        return best;
    }
    if (px && py) return pc[px & py];
    if (px) return one_side[y][px];
    if (py) return one_side[x][py];
    int best = 0;
    for (int es = contained[x]; es; es &= es - 1) {
        int p = edge[first_bit(es)] | outside[x];
        int value = one_side[y][p];
        if (value > best) best = value;
    }
    return best;
}

typedef struct {
    Mask x, y, px, py;
    int upper;
} Split;

static Split active[MAX_M + 1][SIZE / 2];
static int intersection, pair_count, best_scaled, best_i;
static int order[MAX_M], best_order[MAX_M];

static void visit(int used, int depth, int next, int total, int count) {
    ++nodes;
    order[depth] = next;
    int after = used | (1 << next), e = edge[next], pending = 0;
    for (int i = 0; i < count; ++i) {
        Split s = active[depth][i];
        int changed = 0;
        if (!s.px && (s.x & e) == e) {
            s.px = e | prefix_neighbors(used, s.x);
            changed = 1;
        }
        if (!s.py && (s.y & e) == e) {
            s.py = e | prefix_neighbors(used, s.y);
            changed = 1;
        }
        if (changed) {
            int upper = split_bound(s.x, s.y, s.px, s.py);
            assert(upper <= s.upper);
            total += upper - s.upper;
            s.upper = upper;
        }
        if (s.upper && ((!s.px && contained[s.x]) || (!s.py && contained[s.y])))
            active[depth + 1][pending++] = s;
    }
    if (total * size <= best_scaled * pair_count || pending == 0) {
        if (total * size > best_scaled * pair_count) {
            /* Every omitted split now has exact B (including any upper 0). */
            assert(pending == 0);
            best_scaled = total * (size / pair_count);
            best_i = intersection;
            memcpy(best_order, order, (depth + 1) * sizeof *order);
            int tail = depth + 1;
            for (int j = 0; j < m; ++j)
                if (!(after & (1 << j))) best_order[tail++] = j;
        }
        covered += factorial[m - depth - 1];
        return;
    }
    for (int rest = ((1 << m) - 1) ^ after; rest; rest &= rest - 1)
        visit(after, depth + 1, first_bit(rest), total, pending);
}

static void survey(void) {
    int top;
    uint64_t requests = 0;
    /* Find an attaining order even with I disjoint from the first edge. */
    best_scaled = -1;
    while (scanf("%d %d", &intersection, &top) == 2) {
        assert(0 <= intersection && intersection <= full && 0 <= top && top < m);
        assert(!(intersection & edge[top]));
        int d = full ^ intersection, anchor = d & -d, total = 0;
        pair_count = 0;
        /* Exchange X and Y to put anchor in X. */
        for (int s = d; s; s = (s - 1) & d) {
            if (!(s & anchor)) continue;
            int x = intersection | s, y = full ^ s;
            assert(contained[x] || contained[y]);
            int upper = split_bound(x, y, 0, 0);
            active[0][pair_count++] = (Split){x, y, 0, 0, upper};
            total += upper;
        }
        assert(2 * pair_count == (1 << pc[d]));
        unsigned __int128 previous = covered;
        visit(0, 0, top, total, pair_count);
        assert(covered - previous == factorial[m - 1]);
        ++requests;
    }
    assert(feof(stdin) && requests);
    printf("requests=%" PRIu64 " tails=", requests);
    print_u128(covered);
    printf(" nodes=%" PRIu64 " scaled=%d denom=%d I=%d order=", nodes,
           best_scaled, size, best_i);
    for (int j = 0; j < m; ++j) printf("%s%d", j ? "," : "", best_order[j]);
    printf(" cpu=%.6f\n", (double)clock() / CLOCKS_PER_SEC);
}

/* Reference mode uses all oriented splits, with both the actual vertex
   priority rule and the upper bound B. Prefix pivots are checked as well. */
static void evaluate(void) {
    int vertices[MAX_N], f[SIZE], pv[SIZE], edge_pv[SIZE];
    int sample = 0;
    while (scanf("%d", &order[0]) == 1) {
        for (int j = 1; j < m; ++j) assert(scanf("%d", &order[j]) == 1);
        for (int j = 0; j < n; ++j) assert(scanf("%d", &vertices[j]) == 1);
        int edge_seen = 0, vertex_seen = 0;
        for (int j = 0; j < m; ++j) {
            assert(0 <= order[j] && order[j] < m);
            edge_seen |= 1 << order[j];
        }
        for (int j = 0; j < n; ++j) {
            assert(0 <= vertices[j] && vertices[j] < n);
            vertex_seen |= 1 << vertices[j];
        }
        assert(edge_seen + 1 == (1 << m) && vertex_seen == full);
        int prefix = 0;
        for (int j = 0; j < sample % (m + 1); ++j) prefix |= 1 << order[j];
        ++sample;
        for (int x = 0; x < size; ++x) {
            int used = 0;
            edge_pv[x] = f[x] = 0;
            for (int j = 0; j < m; ++j) {
                int e = edge[order[j]];
                if ((e & x) == e) {
                    f[x] = e;
                    edge_pv[x] = e | prefix_neighbors(used, x);
                    break;
                }
                used |= 1 << order[j];
            }
            for (int j = 0; !f[x] && j < n; ++j) f[x] = x & (1 << vertices[j]);
        }
        for (int x = 0; x < size; ++x) {
            pv[x] = 0;
            for (int v = 0; v < n; ++v) pv[x] |= f[x | (1 << v)] & (1 << v);
            if (contained[x]) assert(pv[x] == edge_pv[x]);
        }
        for (int i = 0; i < size; ++i) {
            int d = full ^ i, ksum = 0, bsum = 0, s = d;
            for (;;) {
                int x = i | s, y = full ^ s;
                assert(contained[x] || contained[y]);
                int k = pc[pv[x] & pv[y]];
                int b = split_bound(x, y, edge_pv[x], edge_pv[y]);
                assert(k <= b);
                assert(!(i & edge[order[0]]) || b <= 2);
                int px = (contained[x] & prefix) ? edge_pv[x] : 0;
                int py = (contained[y] & prefix) ? edge_pv[y] : 0;
                assert(b <= split_bound(x, y, px, py));
                ksum += k;
                bsum += b;
                if (!s) break;
                s = (s - 1) & d;
            }
            printf("%d %d%c", ksum, bsum, i == full ? '\n' : ' ');
        }
    }
    assert(feof(stdin));
}

int main(int argc, char **argv) {
    assert(argc >= 4);
    n = atoi(argv[2]);
    assert(n >= 3 && n <= MAX_N && argc == 3 + n);
    for (int i = 0; i < n; ++i) adj[i] = atoi(argv[3 + i]);
    init_graph();
    if (!strcmp(argv[1], "survey")) survey();
    else if (!strcmp(argv[1], "evaluate")) evaluate();
    else return 2;
    return 0;
}
