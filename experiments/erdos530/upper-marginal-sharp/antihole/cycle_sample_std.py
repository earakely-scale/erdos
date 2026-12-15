"""Standard-library sampler for a C_n rule list (t-f349ff0cff, after cx-brisk-tern's review 42673/42743).
Runs under `python3 -I -S` (no numpy, no site-packages). Shares no code with graphs.py, enum_fast.py, enum_conn.py,
bern_fast.py, sample_count.py or cycle_sample_check.py; C_n is built here from scratch (i ~ j iff j - i = +-1 mod n).

The connected subsets of C_n are the arcs {i, i+1, ..., i+L-1} (1 <= L <= n-1) and V itself. By Lemma CC
(NOTES.md section 8), for weights a >= 1, the maximum-a independent subsets of X are the unions of those of the
components of G[X], so a is generic iff every arc and V has a unique maximum, and then f_a(X) is the union of f_a(C)
over the components C of X. So a rule is identified by its values on the n(n-1)+1 connected sets (its "key").

1. [exact] Every listed rule f (2^n bitmasks f(X), one class per orbit) satisfies f(X) = union of f(C) over the
   components C of G[X], for every X. Hence two listed rules, or a listed rule and a sampled f_a, are equal iff
   their keys are equal. The orbit of each class under the 2n dihedral symmetries is expanded on keys; orbits must be
   pairwise disjoint. The orbit-size histogram and the number of rules are printed.
2. [sampling] Random integer weights a >= 1 (random.Random(seed), three distributions: uniform on [1, 2^24),
   log-uniform up to 2^24, near-equal 2^20 +- 2^12, in rotation). For each a, an exact path dynamic program over
   every arc (start i, extended one vertex at a time) gives the optimum value, the NUMBER of optimal independent sets
   and one optimal set; V is done by the two cases v_0 out (arc 1..n-1) / v_0 in (a_0 + arc 2..n-2). a is kept iff
   every count is 1 (generic); its key must be the key of a listed rule's orbit element.
3. --negative: the class hit by the first kept sample is dropped before step 2, so the run must report it missing
   and exit 1.
Exit status 0 iff every check passes and no sampled rule is missing.
Usage: python3 -I -S cycle_sample_std.py RULES(.json or .json.gz) [N, default 100000] [--n 11] [--seed 7] [--negative]"""
import sys, re, gzip, random, argparse
from array import array
if not __debug__: raise RuntimeError("run with assertions enabled")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('rules'); ap.add_argument('N', type=int, nargs='?', default=100000)
    ap.add_argument('--n', type=int, default=11, help='cycle length (odd, 5..15)')
    ap.add_argument('--seed', type=int, default=7)
    ap.add_argument('--negative', action='store_true')
    args = ap.parse_args()
    n = args.n
    if not (5 <= n <= 15 and n % 2 == 1): ap.error('--n must be odd, 5..15')
    if args.N < 1: ap.error('N must be >= 1')
    full = 1 << n; V = full - 1
    # ---- connected sets: arcs (i, L) and V ----
    arc = lambda i, L: sum(1 << ((i + t) % n) for t in range(L))
    conn = [arc(i, L) for L in range(1, n) for i in range(n)] + [V]
    assert len(set(conn)) == n * (n - 1) + 1
    cidx = {X: j for j, X in enumerate(conn)}

    def components(X):           # components of C_n[X] as bitmasks (X != V)
        if X == V: return [V]
        comps, seen = [], 0
        for v in range(n):
            if X >> v & 1 and not (X >> ((v - 1) % n) & 1):     # v starts a maximal arc of X
                c, u = 0, v
                while X >> u & 1: c |= 1 << u; u = (u + 1) % n
                comps.append(c); seen |= c
        assert seen == X
        return comps
    comps = [[cidx[c] for c in components(X)] for X in range(1, full)]
    multi = [(X, cs) for X, cs in zip(range(1, full), comps) if len(cs) > 1]
    # ---- the 2n symmetries ----
    perms = [[(v + r) % n for v in range(n)] for r in range(n)] + [[(r - v) % n for v in range(n)] for r in range(n)]
    assert len({tuple(p) for p in perms}) == 2 * n
    img = lambda p, S: sum(1 << p[v] for v in range(n) if S >> v & 1)
    for p in perms:              # automorphisms: edges to edges
        assert all(img(p, (1 << v) | (1 << ((v + 1) % n))) in {(1 << u) | (1 << ((u + 1) % n)) for u in range(n)}
                   for v in range(n))
    pm = [[img(p, S) for S in range(full)] for p in perms]
    # g = p.f: g(pX) = p f(X), so key(g)[j] = pm[f[p^-1 conn[j]]]
    pinv = []
    for k, p in enumerate(perms):
        q = [0] * n
        for v in range(n): q[p[v]] = v
        pinv.append([cidx[img(q, X)] for X in conn])
    # ---- 1. the list ----
    op = gzip.open if args.rules.endswith('.gz') else open
    with op(args.rules, 'rt') as fh: text = fh.read()
    assert text.lstrip().startswith('[[') and text.rstrip().endswith(']]')
    orbit_of, sizes, ncls = {}, {}, 0
    for mt in re.finditer(r'\[([0-9, ]+)\]', text):
        f = [int(t) for t in mt.group(1).split(',')]
        assert len(f) == full and f[0] == 0, "bad rule length"
        for X, cs in multi:      # f(X) is the union over the components (Lemma CC holds for every listed rule)
            u = 0
            for j in cs: u |= f[conn[j]]
            assert f[X] == u, "class %d: f(%d) is not the union over the components" % (ncls, X)
        fk = [f[X] for X in conn]
        orb = set()
        for k in range(2 * n):
            m, iv = pm[k], pinv[k]
            orb.add(array('H', [m[fk[iv[j]]] for j in range(len(conn))]).tobytes())
        for b in orb:
            assert b not in orbit_of, "two listed classes share an orbit"
            orbit_of[b] = ncls
        sizes[len(orb)] = sizes.get(len(orb), 0) + 1
        ncls += 1
    del text
    print('listed classes', ncls, 'orbit sizes {size: classes}', dict(sorted(sizes.items())), 'rules', len(orbit_of), flush=True)
    # ---- 2. sampling ----
    rng = random.Random(args.seed)
    def draw(dist):
        if dist == 0: return [rng.randrange(1, 1 << 24) for _ in range(n)]
        if dist == 1: return [max(1, int(2.0 ** (rng.random() * 24))) for _ in range(n)]
        return [(1 << 20) + rng.randint(-(1 << 12), 1 << 12) for _ in range(n)]

    def solve(a):                # key of f_a, or None if a is not generic
        best = [0] * len(conn)
        for i in range(n):       # path DP along i, i+1, ...: (value, count, set) for prefixes of length k-2, k-1
            v2, c2, s2 = 0, 1, 0
            v1, c1, s1 = 0, 1, 0
            for L in range(1, n):
                u = (i + L - 1) % n
                vin = v2 + a[u]
                if vin > v1: v, c, s = vin, c2, s2 | (1 << u)
                elif vin < v1: v, c, s = v1, c1, s1
                else: v, c, s = v1, c1 + c2, s1
                if c != 1: return None
                best[(L - 1) * n + i] = (v, s)
                v2, c2, s2, v1, c1, s1 = v1, c1, s1, v, c, s
        vo, so = best[(n - 2) * n + 1]                       # v_0 out: arc 1..n-1
        vi, si = best[(n - 4) * n + 2]                       # v_0 in: a_0 + arc 2..n-2
        vi += a[0]; si |= 1
        if vo == vi: return None
        best[-1] = (vo, so) if vo > vi else (vi, si)
        return array('H', [s for _, s in best]).tobytes()

    N = args.N; kept = drawn = 0; batch = 0
    hit, classes_hit = set(), set(); missing = 0; first_missing = None; dropped = None
    while kept < N:
        dist = batch % 3; batch += 1
        for _ in range(min(10000, N - kept)):
            a = draw(dist); drawn += 1
            assert min(a) >= 1 and max(a) < 1 << 30
            b = solve(a)
            if b is None: continue
            kept += 1
            if args.negative and dropped is None:
                dropped = orbit_of[b]
                for k in [k for k, c in orbit_of.items() if c == dropped]: del orbit_of[k]
                print('negative control: dropped class', dropped, flush=True)
            hit.add(b)
            if b in orbit_of: classes_hit.add(orbit_of[b])
            else:
                missing += 1
                if first_missing is None: first_missing = a
            if kept >= N: break
        print('batch', batch, 'distribution', dist, 'drawn', drawn, 'kept (generic)', kept, 'missing', missing, flush=True)
    print('samples kept', kept, 'of', drawn, 'drawn; distinct rules hit', len(hit), 'classes hit', len(classes_hit), 'of', ncls, flush=True)
    if missing:
        print('MISSING: %d sampled rules are not in the list; the first comes from a =' % missing, first_missing, flush=True)
        sys.exit(1)
    print('ALL SAMPLED RULES IN THE LIST', flush=True)


if __name__ == '__main__':
    main()
