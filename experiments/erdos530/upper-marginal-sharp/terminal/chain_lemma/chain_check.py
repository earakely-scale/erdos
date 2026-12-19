"""CHAIN_LEMMA.md exact check (stdlib).  For every core graph H in the range below and every edge orbit e of H,
G'_k = H with e replaced by a path with k interior vertices and G_k = the same with k+2 interior vertices
(so G' is G with a degree-2 chain shortened by 2).  Decide h-perfection of both exactly with hdd.dd (complete vertex
enumeration of the clique + odd-hole polytope, integer rays) and compare.
Range: H connected, 2 <= n <= 5 vertices, all isomorphism classes; each edge orbit of H; k = 0..4; the other edges
of H are all left as they are (family A); or, for n <= 4, every nonempty subset of them is subdivided once
(family B); or, for n = 5, every set of 1 or 2 of them is subdivided once (family C).
Usage: python3 -B chain_check.py [kmax]"""
import sys, itertools, time, resource
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hdd

def canon(n, E, mark=None):
    best = None
    for p in itertools.permutations(range(n)):
        key = (tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)),
               tuple(sorted((p[mark[0]], p[mark[1]]))) if mark else None)
        if best is None or key < best: best = key
    return best

def connected(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    seen, st = {0}, [0]
    while st:
        v = st.pop()
        for u in adj[v]:
            if u not in seen: seen.add(u); st.append(u)
    return len(seen) == n

def cores(nmax):
    out = []
    for n in range(2, nmax + 1):
        pairs = list(itertools.combinations(range(n), 2)); seen = set()
        for mask in range(1, 1 << len(pairs)):
            E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if not connected(n, E): continue
            c = canon(n, E)
            if c in seen: continue
            seen.add(c); out.append((n, list(c[0])))
    return out

def subdivide(n, E, e, k, once):
    """E minus e, plus e as a path with k interior vertices; every edge in `once` gets one interior vertex."""
    V = n; F = []
    for f in E:
        if f == e: continue
        if f in once: F += [(f[0], V), (V, f[1])]; V += 1
        else: F.append(f)
    path = [e[0]] + list(range(V, V + k)) + [e[1]]; V += k
    F += list(zip(path, path[1:]))
    return V, F

def hp(V, F):
    A, adj, R, nh = hdd.rows_of(list(range(V)), F)
    n = len(A)
    rays = hdd.dd(n, R, log=lambda s: None)
    assert all(r[n] > 0 for r in rays)
    integral = all(all(x % r[n] == 0 for x in r[:n]) for r in rays)
    if integral:   # cross-check: the integral vertices must be exactly the stable sets of the graph
        def cnt(rem):
            if not rem: return 1
            v = rem[0]; return cnt(rem[1:]) + cnt([u for u in rem[1:] if u not in adj[v]])
        pts = {tuple(x // r[n] for x in r[:n]) for r in rays}
        assert len(pts) == len(rays) == cnt(list(A)), "vertex list != stable sets"
        assert all(all(not (p[a] and p[b]) for a, b in F) for p in pts)
    else:          # cross-check: some fractional vertex really satisfies every row (exact Fractions)
        from fractions import Fraction
        r = next(r for r in rays if any(x % r[n] for x in r[:n]))
        x = [Fraction(v, r[n]) for v in r[:n]]
        assert all(c * sum(x[j] for j in S) <= rhs for S, c, rhs in R) and min(x) >= 0
    return integral

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
t0 = time.process_time()
C = cores(5)
print(f"core graphs: {len(C)} connected graphs on 2..5 vertices up to isomorphism (1,2,6,21 by n)", flush=True)
stats = {}; npairs = 0; bad = []
for fam in ("A", "B", "C"):
    cnt = {}
    for n, E in C:
        if fam == "B" and n > 4: continue
        if fam == "C" and n != 5: continue
        orbits = {}
        for e in E: orbits.setdefault(canon(n, E, e), e)
        for e in orbits.values():
            rest = [f for f in E if f != e]
            rmax = len(rest) if fam == "B" else 2
            subsets = [()] if fam == "A" else [S for r in range(1, rmax + 1) for S in itertools.combinations(rest, r)]
            for S in subsets:
                h = [hp(*subdivide(n, E, e, k, set(S))) for k in range(kmax + 3)]
                for k in range(kmax + 1):
                    key = (h[k], h[k + 2])
                    stats[key] = stats.get(key, 0) + 1; cnt[key] = cnt.get(key, 0) + 1; npairs += 1
                    if h[k] != h[k + 2]: bad.append((fam, n, E, e, S, k, h[k], h[k + 2]))
    print(f"family {fam}: (hp(G'), hp(G)) counts {dict(sorted(cnt.items()))}", flush=True)
print(f"total pairs (G', G): {npairs}; counts {dict(sorted(stats.items()))}")
conv = [b for b in bad if b[7]]          # G h-perfect, G' not: would refute the converse
fwd = [b for b in bad if not b[7]]       # G' h-perfect, G not: forward direction fails at this chain length
for b in fwd: print(f"forward fails (G' h-perfect, G not): family {b[0]} n={b[1]} H={b[2]} e={b[3]} once={b[4]} G' chain {b[5]} -> G chain {b[5] + 2}")
print("forward failures by G' chain length k (G chain m = k+2):", {k: sum(1 for b in fwd if b[5] == k) for k in range(kmax + 1)})
print("RESULT converse (G h-perfect => G' h-perfect):", "holds on every pair" if not conv else f"FAILS on {len(conv)} pairs")
for b in conv: print("CONVERSE COUNTEREXAMPLE", b)
print(f"cpu {time.process_time() - t0:.1f}s peak RSS {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024} MB", file=sys.stderr)
