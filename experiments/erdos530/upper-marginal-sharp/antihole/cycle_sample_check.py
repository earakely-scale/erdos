"""c9_sample_check.py for any odd cycle C_n, n = --n (default 9), t-f349ff0cff (C11). Same checks, seed and
distributions; with --n 9 its output equals c9_sample_check.py's (logs/sample_C9*.log). Two changes so that it fits
C11's ~10^5 rules in memory: orbit images are keyed by a 16-byte BLAKE2b digest of the rule, and the orbit minimum is
compared as big-endian uint16 bytes (the same order as the lexicographic order of the tuples).
Independent check of a C_n rule list such as logs/rules_C11.json.gz (.gz accepted). Shares no code with graphs.py,
enum_fast.py, enum_conn.py, bern_fast.py or sample_count.py; C_n is built here from scratch (i ~ j iff j - i = +-1 mod n).
1. [exact] Every listed rule f (a list of the 2^n sets f(X), as bitmasks) picks a maximal independent subset of X for
   every X, is the lexicographic minimum of its orbit under the 2n dihedral symmetries, and the listed rules are
   distinct. The orbits are expanded; the histogram of orbit sizes and their sum (the number of rules the list stands
   for) are printed.
2. [sampling] Random integer weight vectors a >= 1 with seed 2 and three distributions unlike enum_fast.py's (uniform
   on [1, 2^24), log-uniform up to 2^24, and near-equal weights 2^20 +- 2^12). A vector is kept only if it is generic:
   every X has a unique maximum-a independent subset (exact int64 arithmetic, so ties are detected exactly). For each
   kept a, f_a(X) is that subset, and f_a must be one of the expanded rules. Draws continue until N vectors are kept.
3. --negative: a negative control. The class hit by the first kept sample is dropped from the list before step 2, so
   the run must report it missing (and exit 1).
Exit status 0 iff every check passes and no sampled rule is missing.
Usage: python3 -B cycle_sample_check.py RULES [N, default 60000] [--n 11] [--negative]"""
import sys, json, gzip, hashlib, argparse
import numpy as np
if not __debug__: raise RuntimeError("run with assertions enabled")

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('rules'); ap.add_argument('N', type=int, nargs='?', default=60000)
    ap.add_argument('--n', type=int, default=9, help='cycle length (odd, 5..15)')
    ap.add_argument('--negative', action='store_true')
    args = ap.parse_args()
    if not (5 <= args.n <= 15 and args.n % 2 == 1): ap.error('--n must be odd, 5..15')
    if args.N < 1: ap.error('N must be >= 1')
    negative = args.negative; N = args.N
    n = args.n; full = 1 << n
    key = lambda g: hashlib.blake2b(g.astype(np.uint16).tobytes(), digest_size=16).digest()
    nbr = [(1 << ((v + 1) % n)) | (1 << ((v - 1) % n)) for v in range(n)]
    indep = [S for S in range(full) if all(not (S >> v & 1 and nbr[v] & S) for v in range(n))]
    luc = [2, 1]
    while len(luc) <= n: luc.append(luc[-1] + luc[-2])
    assert len(indep) == luc[n]                                # Lucas number L_n (L_9 = 76, L_11 = 199)
    isind = np.zeros(full, dtype=bool); isind[indep] = True
    # ---- the 2n symmetries, as maps on bitmasks ----
    perms = [[(v + r) % n for v in range(n)] for r in range(n)] + [[(r - v) % n for v in range(n)] for r in range(n)]
    assert len({tuple(p) for p in perms}) == 2 * n
    for p in perms:   # automorphisms of C_n
        assert all((nbr[p[u]] >> p[v] & 1) == (nbr[u] >> v & 1) for u in range(n) for v in range(n))
    X = np.arange(full)
    pm = [sum(((X >> v) & 1) << p[v] for v in range(n)) for p in perms]      # image of each mask
    inv = [np.argsort(m) for m in pm]                                          # pm[inv[Y]] = Y
    for m, iv in zip(pm, inv): assert sorted(m.tolist()) == list(range(full)) and (m[iv] == X).all()
    act = lambda f, k: pm[k][f[inv[k]]]                                        # g(pm X) = pm f(X)
    # ---- 1. the list ----
    L = [np.array(f, dtype=np.int64) for f in json.load((gzip.open if args.rules.endswith('.gz') else open)(args.rules, 'rt'))]
    print('listed classes', len(L), flush=True)
    for f in L:
        assert f.shape == (full,)
        assert ((f & ~X) == 0).all(), "f(X) not inside X"
        assert isind[f].all(), "f(X) not independent"
        for v in range(n):     # maximal: every v in X - f(X) has a neighbour in f(X)
            out = ((X >> v) & 1).astype(bool) & ~(((f >> v) & 1).astype(bool))
            assert ((f[out] & nbr[v]) != 0).all(), "f(X) not maximal in X"
    keys, orbit_of, sizes = [], {}, {}
    for c, f in enumerate(L):
        orb = {}
        for k in range(2 * n):
            g = act(f, k); orb[key(g)] = g
        canon = min(g.astype('>u2').tobytes() for g in orb.values())
        assert canon == f.astype('>u2').tobytes(), "class %d is not the minimum of its orbit" % c
        keys.append(key(f))
        for b in orb:
            assert b not in orbit_of, "two listed classes share an orbit"
            orbit_of[b] = c
        sizes[len(orb)] = sizes.get(len(orb), 0) + 1
    assert len(set(keys)) == len(L)
    print('orbit sizes {size: classes}', dict(sorted(sizes.items())), 'rules', len(orbit_of), flush=True)
    # ---- 2. sampling ----
    Ind = np.array([[(S >> v) & 1 for v in range(n)] for S in indep], dtype=np.int64)   # L_n x n
    cols = [np.array([k for k, S in enumerate(indep) if S & ~x == 0]) for x in range(full)]
    IND = np.array(indep, dtype=np.int64)
    rng = np.random.default_rng(2)
    def draw(dist, m):
        if dist == 0: return rng.integers(1, 1 << 24, size=(m, n))
        if dist == 1: return np.floor(2.0 ** (rng.random((m, n)) * 24)).astype(np.int64)
        return (1 << 20) + rng.integers(-(1 << 12), (1 << 12) + 1, size=(m, n))
    kept = drawn = 0; hit, classes_hit = set(), {}
    missing = 0; dropped = None; first_missing = None
    batch = 0
    while kept < N:
        m = min(10000, N - kept); A = draw(batch % 3, m); batch += 1; drawn += m
        assert (A >= 1).all() and A.max() < 1 << 30
        Wt = A @ Ind.T                                                     # exact weights, int64
        F = np.zeros((m, full), dtype=np.int64); gen = np.ones(m, dtype=bool)
        for x in range(full):
            sub = Wt[:, cols[x]]; top = sub.max(1)
            gen &= (sub == top[:, None]).sum(1) == 1
            F[:, x] = IND[cols[x][sub.argmax(1)]]
        F = F[gen]; Ak = A[gen]; kept += len(F)
        for f, a in zip(F, Ak):
            b = key(f)
            if negative and dropped is None:
                dropped = orbit_of[b]          # drop the first sample's class (its whole orbit)
                for k in [k for k, c in orbit_of.items() if c == dropped]: del orbit_of[k]
                print('negative control: dropped class', dropped, flush=True)
            hit.add(b)
            if b in orbit_of: classes_hit[orbit_of[b]] = classes_hit.get(orbit_of[b], 0) + 1
            else:
                missing += 1
                if first_missing is None: first_missing = a.tolist()
        print('batch', batch, 'distribution', (batch - 1) % 3, 'drawn', drawn, 'kept (generic)', kept, 'missing', missing, flush=True)
    print('samples kept', kept, 'of', drawn, 'drawn; distinct rules hit', len(hit), 'classes hit', len(classes_hit), 'of', len(L), flush=True)
    if missing:
        print('MISSING: %d sampled rules are not in the list; the first comes from a =' % missing, first_missing, flush=True)
        sys.exit(1)
    print('ALL SAMPLED RULES IN THE LIST', flush=True)

if __name__ == '__main__':
    main()
