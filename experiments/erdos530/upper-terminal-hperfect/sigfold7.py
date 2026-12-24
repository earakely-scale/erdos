"""SIGFOLD7 (Erdos #530, BOUND P8n, t-016653b28e): odd atom sizes via blown-up odd antiholes.

A_{t,k}: the odd antihole C7bar, C9bar, ... = complement of C_{2k+1} (k >= 3), vertex 0 kept single,
every other vertex i = 1..2k replaced by a stable set P_i of t twins; P_i complete to P_j iff
i, j are non-consecutive mod 2k+1.  n = 2kt+1, Delta = (2k-2)t, and every transversal
{0} x P_1 x ... x P_2k induces C_{2k+1}bar, so t^(2k) atoms of size a = 2k+1 through vertex 0.

Part 0 (exact, k = 3, 4, 5): C_{2k+1}bar is minimally non-h-perfect -- clique number k
(all cliques enumerated), x = 1/k satisfies every clique inequality and every odd-cycle
inequality (|C|/k <= (|C|-1)/2 for every length 3 <= |C| <= 2k+1, k >= 3), weighted alpha = 2
(brute force) < (2k+1)/k; and C_{2k+1}bar - v is perfect (omega = chi on every induced
subgraph, brute force), hence h-perfect.  Also: every graph on <= 5 vertices is h-perfect
(all 1,024 labelled 5-vertex graphs: perfect by brute force, or isomorphic to C_5), so a = 3, 5
carry no atom.
Part 1 (exact replay, ordinary table, T = L^2 copies): sigfold4.make_host + the unchanged
refiner (via sigfold): (k, t, L) = (3, 2, 9), (3, 3, 13), (4, 2, 13), 1 pool; asserts as
sigfold6.row, with each transversal an induced antihole and t^(2k) distinct signatures.
Control (3, 2, 8): only rule 1 fails; asserts the output is not the clean copies.
Part 2 (exact arithmetic, both tables): t_max(L, k) = floor((L-1)/(2k-2)) and k(L) >= 1 pools
with (T0)/(T2) in closed form, for k = 3..6 and L up to 1000.

Imports sigfold4.py / sigfold6.py (and through them sigfold.py, reach_fastrefine.py, ...)
unchanged.  Deterministic log on stdout; timing on stderr; refuses to run without assertions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold4                                        # noqa: E402  (sets sys.path)
import sigfold6                                        # noqa: E402
from sigfold4 import sidon_offsets, make_host, max_site  # noqa: E402
from sigfold import census, refine, thresholds, witness_from_pair  # noqa: E402
from sigfold6 import cliques                            # noqa: E402


def anti_adj(s):
    """C_s bar on 0..s-1."""
    return {i: {j for j in range(s) if (j - i) % s not in (0, 1, s - 1)} for i in range(s)}


def blown_antihole(t, k):
    s = 2 * k + 1
    parts = [[0]] + [list(range(1 + (i - 1) * t, 1 + i * t)) for i in range(1, s)]
    A = anti_adj(s)
    edges = [(u, v) for i, j in combinations(range(s), 2) if j in A[i]
             for u in parts[i] for v in parts[j]]
    edges = [tuple(sorted(e)) for e in edges]
    e0 = (2 * k - 2) * t + ((2 * k + 1) * (k - 1) - (2 * k - 2)) * t * t
    assert len(set(edges)) == len(edges) == e0
    return edges, parts


def is_antihole(A, adj):
    s = len(A)
    for i, j in combinations(range(s), 2):
        if (A[j] in adj[A[i]]) != ((j - i) % s not in (1, s - 1)):
            return False
    return True


# ---------- Part 0 ----------

def alpha_w(adj, w):
    vs = sorted(adj)
    best = 0
    for mask in range(1 << len(vs)):
        S = [v for i, v in enumerate(vs) if mask >> i & 1]
        if all(b not in adj[a] for a, b in combinations(S, 2)):
            best = max(best, sum(w[v] for v in S))
    return best


def chrom(vs, adj):
    vs = list(vs)
    for c in range(1, len(vs) + 1):
        col = {}

        def go(i):
            if i == len(vs):
                return True
            v = vs[i]
            for x in range(c):
                if all(col.get(u) != x for u in adj[v]):
                    col[v] = x
                    if go(i + 1):
                        return True
                    del col[v]
            return False
        if go(0):
            return c
    return 0


def omega(vs, adj):
    vs = list(vs)
    best = 0
    for mask in range(1, 1 << len(vs)):
        S = [v for i, v in enumerate(vs) if mask >> i & 1]
        if len(S) > best and all(b in adj[a] for a, b in combinations(S, 2)):
            best = len(S)
    return best


def perfect(adj):
    vs = sorted(adj)
    for mask in range(1, 1 << len(vs)):
        S = [v for i, v in enumerate(vs) if mask >> i & 1]
        sub = {v: adj[v] & set(S) for v in S}
        if omega(S, sub) != chrom(S, sub):
            return False
    return True


def is_c5(adj):
    if len(adj) != 5 or any(len(adj[v]) != 2 for v in adj):
        return False
    seen, stack = {0}, [0]
    while stack:
        for u in adj[stack.pop()]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return len(seen) == 5


def part0(log):
    log("| k | antihole | cliques | omega | x=1/k feasible | x.1 | alpha | C-v perfect (all v) |")
    log("|---|---|---|---|---|---|---|---|")
    for k in (3, 4, 5):
        s = 2 * k + 1
        adj = anti_adj(s)
        cl = cliques(adj)
        om = max(map(len, cl))
        x = Fraction(1, k)
        ok = om == k and all(len(c) * x <= 1 for c in cl) and \
            all(L * x <= Fraction(L - 1, 2) for L in range(3, s + 1, 2))
        a = alpha_w(adj, {v: 1 for v in adj})
        assert ok and a == 2 and s * x > a
        sub_ok = True
        for v in range(s):              # vertex-transitive, but check every v
            sub = {u: adj[u] - {v} for u in adj if u != v}
            sub_ok &= perfect(sub)
        assert sub_ok
        log(f"| {k} | C_{s}bar | {len(cl)} | {om} | yes | {s * x} | {a} | yes |")
    # every graph on <= 5 vertices is h-perfect: perfect, or C_5 (t-perfect: odd cycle)
    pairs = list(combinations(range(5), 2))
    n_perf = n_c5 = 0
    for mask in range(1 << len(pairs)):
        adj = {v: set() for v in range(5)}
        for i, (a, b) in enumerate(pairs):
            if mask >> i & 1:
                adj[a].add(b)
                adj[b].add(a)
        if perfect(adj):
            n_perf += 1
        else:
            assert is_c5(adj)
            n_c5 += 1
    assert n_perf + n_c5 == 1024 and n_c5 == 12
    log()
    log(f"Labelled graphs on 5 vertices: {n_perf} perfect, {n_c5} imperfect, every imperfect one "
        f"is C_5 (so no atom has <= 5 vertices; graphs on < 5 vertices are induced in these).")


# ---------- Part 1 ----------

def residual(graph_edges, order):
    deg = Counter(v for e in graph_edges for v in e)
    return order - 1 - min(deg[v] for v in range(order)), max(deg.values())


def stop_ok(t, k, level, table):
    t1, _, _, t4, t5 = thresholds(level, table)
    ge, _ = blown_antihole(t, k)
    res, delta = residual(ge, 2 * k * t + 1)
    return delta < t1 and res * (t4 - 1) < t5


def row(log, level, table, pools, t, k):
    degree_cutoff, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    s = 2 * k + 1
    order = 2 * k * t + 1
    graph_edges, parts = blown_antihole(t, k)
    atoms = list(product(*parts))                 # c[i] in P_i, c[0] = 0
    res, dmax = residual(graph_edges, order)
    assert dmax == (2 * k - 2) * t and res == 3 * t - 1
    offsets = sidon_offsets(order)
    copies = cutoff
    host, target, marks, rows = make_host(pools, copies, offsets, graph_edges)
    t0 = time.time()
    live, adj, record, edges, origin, steps, _ = refine(host, target, level, table=table)
    live = set(live)
    name = f"k={k} (C{s}bar) t={t} L={level} {table}, {pools} pool{'s' if pools > 1 else ''}"
    load5 = res * (copies - 1)
    expect = dmax < degree_cutoff and load5 < vertex_cutoff
    copy_sites = {v for rw in rows for v in rw}
    clean = (record == [v for pair in marks for v in pair] and live == copy_sites)
    if not expect:
        assert dmax >= degree_cutoff and load5 < vertex_cutoff    # only rule 1 fails
        assert not clean
        kept = sum(1 for rw in rows if set(rw) <= live and
                   {frozenset((rw[i], rw[j])) for i, j in graph_edges} ==
                   {frozenset((a, b)) for a in rw for b in adj[a] & set(rw)})
        log(f"| {name} (control) | Delta={dmax} vs L={degree_cutoff}; (3t-1)(T-1)={load5} "
            f"vs V={vertex_cutoff} | steps={steps} (clean would be {len(marks)+1}) | "
            f"live={len(live)} of {len(copy_sites)} copy sites | intact copies={kept} of "
            f"{len(rows)} |")
        print(f"  {name} control: {time.time()-t0:.1f}s", file=sys.stderr, flush=True)
        return
    assert clean and steps == len(marks) + 1
    assert {frozenset(c) for c in census.components(live, adj)} == set(map(frozenset, rows))
    lengths = {b - a: (a, b) for a, b in marks}
    assert len(lengths) == len(marks)
    for e in edges:
        a, b = sorted(e)
        assert origin[e] == ("4yes", lengths[b - a])
    m = level ** 8
    assert 1 <= min(host) and max(host) <= m * m
    assert max(host) == max_site(pools, copies, offsets, graph_edges)
    assert len(live) <= len(host) <= 24 * m and len(record) * level <= 12 * len(host)
    delta = max(len(adj[v]) for v in live)
    assert delta == dmax < degree_cutoff
    nonedges = Counter()
    for rw in rows:
        nonedges.update(b - a for a, b in combinations(rw, 2) if b not in adj[a])
    edge_free = sum(c * (c - 1) // 2 for c in nonedges.values())
    assert edge_free <= 24 * m * level ** 3
    assert load5 < vertex_cutoff

    def wit(u, v):
        return witness_from_pair(u, v, origin[frozenset((u, v))][1])
    A = anti_adj(s)
    atom_edges = [[(c[i], c[j]) for i, j in combinations(range(s), 2) if j in A[i]] for c in atoms]
    n_edges = s * (k - 1)
    pool_sigs = []
    mu0 = 0
    for ci, rw in enumerate(rows):
        assert {frozenset((rw[i], rw[j])) for i, j in graph_edges} == \
            {frozenset((a, b)) for a in rw for b in adj[a]}
        sigs = []
        for c, ce in zip(atoms, atom_edges):
            assert is_antihole([rw[i] for i in c], adj)
            sg = frozenset(wit(rw[i], rw[j]) for i, j in ce)
            assert len(sg) == n_edges
            sigs.append(sg)
        assert len(set(sigs)) == len(atoms) == t ** (2 * k)
        mu0 = max(mu0, len(set(sigs)))
        pool = ci // copies
        if ci % copies == 0:
            pool_sigs.append(sigs)
        else:
            assert sigs == pool_sigs[pool]
    n_sig = len(set().union(*map(set, pool_sigs)))
    assert n_sig == pools * t ** (2 * k)
    log(f"| {name} | {len(live)} | {delta} | {len(rows)} | {t ** (2 * k)} | **{mu0}** | "
        f"{mu0 / level ** (2 * k):.3g} | {n_sig} | {n_sig * copies} | {steps} |")
    print(f"  {name}: sites={len(host)} span={offsets[-1]} steps={steps} "
          f"{time.time()-t0:.1f}s", file=sys.stderr, flush=True)


# ---------- Part 2 ----------

def k_of(level, table, t, k):
    _, _, _, t4, _ = thresholds(level, table)
    n = 2 * k * t + 1
    offs = sidon_offsets(n) if n <= 400 else None
    if offs is None:                       # same formula as sigfold4.sidon_offsets, check skipped
        p = sigfold4.least_prime(n)
        offs = tuple(2 * p * i + (i * i) % p for i in range(n))
    e = (2 * k - 2) * t + ((2 * k + 1) * (k - 1) - (2 * k - 2)) * t * t
    edges = [(0, 1)] * e                   # max_site only uses len(graph_edges)
    lo, hi = 0, 1
    while max_site(hi, t4, offs, edges) <= level ** 16:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if max_site(mid, t4, offs, edges) <= level ** 16:
            lo = mid
        else:
            hi = mid
    kk, m = lo, level ** 8
    assert kk >= 1
    C = kk * (2 * e + t4 * n)
    assert C <= 24 * m and 2 * kk * e * level <= 12 * C
    q = kk * (n * (n - 1) // 2 - e) * (t4 * (t4 - 1) // 2)
    assert q <= 24 * m * level ** 3
    return kk


def t_max_closed(level, table, k):
    t1, _, _, t4, t5 = thresholds(level, table)

    def ok(t):                             # Delta = (2k-2)t, residual 3t-1 (asserted in Part 1)
        return (2 * k - 2) * t < t1 and (3 * t - 1) * (t4 - 1) < t5
    t = 0
    while ok(t + 1):
        t += 1
    return t


def part2(log):
    log("| L | table | k | a=2k+1 | t_max | mu_0 = t^(2k) | mu_0 / L^(a-1) | pools k(L) |")
    log("|---|---|---|---|---|---|---|---|")
    for level in (9, 13, 50, 100, 1000):
        for table in ("ordinary", "final"):
            for k in (3, 4, 5, 6):
                t = t_max_closed(level, table, k)
                assert t == (level - 1) // (2 * k - 2)              # rule 1 binds
                if t == 0:
                    continue
                if 2 * k * t + 1 <= 60:            # explicit check of the closed-form degrees
                    assert stop_ok(t, k, level, table) and not stop_ok(t + 1, k, level, table)
                mu = t ** (2 * k)
                kk = k_of(level, table, t, k)
                log(f"| {level} | {table} | {k} | {2*k+1} | {t} | {mu} | "
                    f"{mu / level ** (2 * k):.3g} | {kk} |")


def main():
    lines = []

    def log(s=""):
        lines.append(s)
        print(s, flush=True)

    start = time.time()
    log("# SIGFOLD7 (t-016653b28e): blown-up odd antiholes A_{t,k}, mu >= t^(2k), a = 2k+1")
    log()
    log("## Part 0: C_{2k+1}bar is minimally non-h-perfect; no atom on <= 5 vertices")
    log()
    part0(log)
    print(f"  part0 {time.time()-start:.1f}s", file=sys.stderr, flush=True)
    log()
    log("## Part 1: replays through the refiner (ordinary table, T = L^2 copies)")
    log()
    log("| row | live | Delta | copies | antiholes at vertex 0 per copy | mu_0 | mu_0/L^(a-1) "
        "| signatures N | sum nu_s (subfamily) | steps |")
    log("|---|---|---|---|---|---|---|---|---|---|")
    row(log, 9, "ordinary", 1, 2, 3)
    row(log, 13, "ordinary", 1, 3, 3)
    row(log, 13, "ordinary", 1, 2, 4)
    log()
    log("Control row (k = 3, t = 2 = t_max(8) + 1; rule 1 fails, rule 5 holds):")
    log()
    row(log, 8, "ordinary", 1, 2, 3)
    log()
    log("## Part 2: arithmetic, both tables")
    log()
    part2(log)
    print(f"total {time.time()-start:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
