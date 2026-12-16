/* Optional integer kernels for the ten-vertex, bound-two experiment.
   Each worker calls these functions serially and owns its scratch space. */
#include <stdint.h>
#include <string.h>

enum { N = 10, SETS = 1 << N, COEFFS = 59049 };
static const int stride[N] = {1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683};
static int ternary[SETS], scale[COEFFS], both[COEFFS], single[COEFFS];
static unsigned char cardinality[SETS];
static int64_t layer[N + 1][COEFFS];

void n10_init(void) {
    for (int x = 1; x < SETS; ++x) {
        cardinality[x] = cardinality[x >> 1] + (x & 1);
        ternary[x] = 3 * ternary[x >> 1] + (x & 1);
    }
    for (int i = 0; i < COEFFS; ++i) {
        int k = i, b = 0, s = 0;
        for (int v = 0; v < N; ++v, k /= 3) {
            if (k % 3 == 1) s |= 1 << v;
            if (k % 3 == 2) b |= 1 << v;
        }
        both[i] = b;
        single[i] = s;
        scale[i] = SETS >> cardinality[s];
    }
}

/* Sum over unordered pairs, counting both orientations off the diagonal.
   Each entry is 2^10 times its coefficient of S. */
int n10_roots(const uint16_t *pivot, int *out) {
    memset(out, 0, COEFFS * sizeof(*out));
    for (int x = 0; x < SETS; ++x) {
        int *base = out + ternary[x];
        base[ternary[x]] += cardinality[pivot[x] & x];
        for (int y = 0; y < x; ++y) {
            int winners = pivot[x] & pivot[y] & (x | y);
            base[ternary[y]] += 2 * cardinality[winners];
        }
    }
    int peak = 0;
    for (int i = 0; i < COEFFS; ++i) {
        out[i] *= scale[i];
        if (out[i] > peak) peak = out[i];
    }
    return peak;
}

/* Independent traversal from the selection table. For each ternary index
   enumerate all submasks of the set of singly retained vertices.
   Return the largest scaled coefficient, or -1 if an entry disagrees. */
int n10_check_oriented(const uint16_t *f, const int *root) {
    int pivot[SETS];
    for (int x = 0; x < SETS; ++x) {
        int p = 0;
        for (int v = 0; v < N; ++v) {
            int bit = 1 << v;
            p |= f[x | bit] & bit;
        }
        pivot[x] = p;
    }
    int peak = 0;
    for (int i = 0; i < COEFFS; ++i) {
        int b = both[i], s = single[i], total = 0;
        for (int t = s; ; t = (t - 1) & s) {
            total += cardinality[(b | s) & pivot[b | t] & pivot[b | (s ^ t)]];
            if (t == 0) break;
        }
        int value = total * (SETS >> cardinality[s]);
        if (root[i] != value) return -1;
        if (value > peak) peak = value;
    }
    return peak;
}

/* These are the integer de Casteljau operations in girth5.bisect. */
static void child(const int64_t *parent, int64_t *out, int step, int upper) {
    for (int block = 0; block < COEFFS; block += 3 * step) {
        for (int i = block; i < block + step; ++i) {
            int j = i + step, k = j + step;
            int64_t a = parent[i], b = parent[j], c = parent[k];
            int64_t mid = a + 2 * b + c;
            out[i] = upper ? mid : 4 * a;
            out[j] = upper ? 2 * (b + c) : 2 * (a + b);
            out[k] = upper ? 4 * c : mid;
        }
    }
}

/* A negative coefficient with endpoint indices on every available axis
   persists on some descendant box. Any other negative coefficient can
   be tested by cutting one of its still-available middle coordinates. */
static int visit(int axes, int depth, int parent, int *cuts, int *parents, int *max_depth) {
    const int64_t *coeff = layer[depth];
    int i = 0;
    for (int j = 1; j < COEFFS; ++j) {
        if (coeff[j] < coeff[i]) i = j;
    }
    if (coeff[i] >= 0) return 1;

    int axis = -1;
    int64_t best = 0;
    for (int v = 0; v < N; ++v) {
        if (!(axes & single[i] & (1 << v))) continue;
        int step = stride[v];
        int64_t score = coeff[i - step] + coeff[i + step];
        if (axis < 0 || score > best) {
            axis = v;
            best = score;
        }
    }
    if (axis < 0) return 0;
    ++cuts[axis];
    ++parents[parent];
    if (depth + 1 > *max_depth) *max_depth = depth + 1;
    for (int upper = 0; upper <= 1; ++upper) {
        child(coeff, layer[depth + 1], stride[axis], upper);
        if (!visit(axes ^ (1 << axis), depth + 1, upper + 1, cuts, parents, max_depth)) return 0;
    }
    return 1;
}

/* Root slack is in [-8*1024, 2*1024], since the two-copy count is at
   most ten. A midpoint cut multiplies the absolute bound by at most
   four. There are at most ten cuts along any path, so int64_t suffices. */
int n10_grid(const int *root, int axes, int *cuts, int *parents, int *max_depth) {
    for (int i = 0; i < COEFFS; ++i) layer[0][i] = 2 * SETS - root[i];
    memset(cuts, 0, N * sizeof(*cuts));
    memset(parents, 0, 3 * sizeof(*parents));  /* root, lower child, upper child */
    *max_depth = 0;
    return visit(axes, 0, 0, cuts, parents, max_depth);
}
