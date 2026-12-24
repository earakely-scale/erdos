"""SIGFOLD6 (Erdos #530, BOUND P8m, t-161403c892): blown-up odd wheels W_{2r+1} on terminal outputs.

B_{t,r}: hub 0, rim parts P_0..P_{2r} of t vertices each (part i = 1+i*t .. (i+1)*t), hub adjacent
to all (2r+1)t rim vertices, P_i complete to P_{i+1 mod 2r+1}, no other edges.
n = (2r+1)t+1, e = (2r+1)(t+t^2), hub degree (2r+1)t, rim degree 2t+1.  One vertex per part gives
t^(2r+1) induced W_{2r+1} through the hub.  SIGFOLD5 is the case r = 2.

Part 0 (exact, r = 2..5): W_{2r+1} is not h-perfect -- x = 1/3 satisfies every clique and every
odd-cycle inequality (all cycles and cliques enumerated) and has weight r + 1/3 for the weights
(1 on the rim, r on the hub), whose exact maximum over stable sets is r (brute force).
Part 1 (exact replay, ordinary table, T = L^2 copies): sigfold4.make_host + the unchanged
reach_fastrefine.refine (via sigfold), r = 3, t = 2, L = 15 and r = 4, t = 2, L = 19, 1 pool; asserts output = copies,
steps = ke+1, every edge from its own rule-4 Yes, (T0)-(T2) as SIGFOLD5 asserts them, each hub set
an induced W7, t^7 pairwise distinct 14-element signatures per copy, equal across the pool.
Control r = 3, t = 2, L = 14: only rule 1 fails; asserts the output is not the clean copies.
Part 2 (exact arithmetic, both tables): t_max(L, r) = floor((L-1)/(2r+1)) for every r with
t_max >= 1, (T0)/(T2) in closed form at the largest pool count k(L, r) >= 1, and the best
mu_hub = max_r t_max^(2r+1) (superpolynomial in L).

Imports sigfold4.py / sigfold5.py (and through them sigfold.py, reach_fastrefine.py, ...) unchanged.
Deterministic log on stdout; timing on stderr; refuses to run without assertions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import log as ln
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold4                                        # noqa: E402  (sets sys.path)
import sigfold5                                        # noqa: E402,F401  (r = 2 reference)
from sigfold4 import sidon_offsets, make_host, max_site  # noqa: E402
from sigfold import census, refine, thresholds, witness_from_pair  # noqa: E402


def blown_wheel(t, r):
    s = 2 * r + 1
    parts = [list(range(1 + i * t, 1 + (i + 1) * t)) for i in range(s)]
    edges = [(0, v) for p in parts for v in p]
    for i in range(s):
        edges += [(u, v) for u in parts[i] for v in parts[(i + 1) % s]]
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) == s * (t + t * t)
    wheels = [(0,) + c for c in product(*parts)]
    return edges, parts, wheels


def is_odd_wheel(A, adj, r):
    """A = (hub, c_0, ..., c_2r): hub sees every c_i, rim is an induced C_{2r+1}."""
    hub, rim = A[0], A[1:]
    s = len(rim)
    assert s == 2 * r + 1
    if not all(c in adj[hub] for c in rim):
        return False
    for i, j in combinations(range(s), 2):
        if ((rim[j] in adj[rim[i]]) != ((j - i) % s in (1, s - 1))):
            return False
    return True


# ---------- Part 0: W_{2r+1} is not h-perfect (exact) ----------

def wheel_graph(r):
    s = 2 * r + 1
    adj = {v: set() for v in range(s + 1)}
    for i in range(s):
        for a, b in ((0, i + 1), (i + 1, (i + 1) % s + 1)):
            adj[a].add(b)
            adj[b].add(a)
    return adj


def cliques(adj):
    out = []

    def grow(c, cand):
        out.append(c)
        for v in sorted(cand):
            if v > c[-1]:
                grow(c + [v], cand & adj[v])
    for v in adj:
        grow([v], set(adj[v]))
    return out


def cycles(adj):
    """Vertex sets of all cycles (each cycle once by its least vertex)."""
    out = set()

    def dfs(start, path, seen):
        for u in adj[path[-1]]:
            if u == start and len(path) >= 3:
                out.add(frozenset(path))
            elif u > start and u not in seen:
                seen.add(u)
                dfs(start, path + [u], seen)
                seen.discard(u)
    for v in adj:
        dfs(v, [v], {v})
    return out


def part0(log):
    log("| r | wheel | cliques | odd cycles | max clique | x=1/3 feasible | x.w | alpha_w |")
    log("|---|---|---|---|---|---|---|---|")
    third = Fraction(1, 3)
    for r in range(2, 6):
        adj = wheel_graph(r)
        cl = cliques(adj)
        cy = [c for c in cycles(adj) if len(c) % 2]
        ok = all(len(c) * third <= 1 for c in cl) and \
            all(len(c) * third <= Fraction(len(c) - 1, 2) for c in cy)
        assert ok and max(map(len, cl)) == 3
        w = {v: (r if v == 0 else 1) for v in adj}
        xw = sum(w.values()) * third
        best = 0
        verts = sorted(adj)
        for mask in range(1 << len(verts)):
            S = [v for i, v in enumerate(verts) if mask >> i & 1]
            if all(b not in adj[a] for a, b in combinations(S, 2)):
                best = max(best, sum(w[v] for v in S))
        assert best == r and xw == r + third
        log(f"| {r} | W_{2*r+1} | {len(cl)} | {len(cy)} | 3 | yes | {xw} | {best} |")


# ---------- stop conditions ----------

def stop_ok(t, r, level, table):
    """rule 1: hub degree (2r+1)t < L; rule 5: rim residual ((2r-1)t - 1)(T-1) < V."""
    t1, _, _, t4, t5 = thresholds(level, table)
    return (2 * r + 1) * t < t1 and ((2 * r - 1) * t - 1) * (t4 - 1) < t5


def t_max(r, level, table):
    t = 0
    while stop_ok(t + 1, r, level, table):
        t += 1
    return t


# ---------- Part 1 ----------

def row(log, level, table, pools, t, r):
    degree_cutoff, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    s = 2 * r + 1
    order = s * t + 1
    graph_edges, parts, wheels = blown_wheel(t, r)
    offsets = sidon_offsets(order)
    copies = cutoff
    host, target, marks, rows = make_host(pools, copies, offsets, graph_edges)
    t0 = time.time()
    live, adj, record, edges, origin, steps, _ = refine(host, target, level, table=table)
    live = set(live)
    name = f"r={r} t={t} L={level} {table}, {pools} pool{'s' if pools > 1 else ''}"
    degrees = Counter(v for e in graph_edges for v in e)
    load5 = (order - 1 - min(degrees.values())) * (copies - 1)
    expect = stop_ok(t, r, level, table)
    copy_sites = {v for rw in rows for v in rw}
    clean = (record == [v for pair in marks for v in pair] and live == copy_sites)
    if not expect:
        assert s * t >= degree_cutoff and load5 < vertex_cutoff    # only rule 1 fails
        assert not clean
        kept = sum(1 for rw in rows if set(rw) <= live and
                   {frozenset((rw[i], rw[j])) for i, j in graph_edges} ==
                   {frozenset((a, b)) for a in rw for b in adj[a] & set(rw)})
        log(f"| {name} (control) | {s}t={s*t} vs L={degree_cutoff}; ({2*r-1}t-1)(T-1)={load5} "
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
    assert delta == max(degrees.values()) == s * t < degree_cutoff
    nonedges = Counter()
    for rw in rows:
        nonedges.update(b - a for a, b in combinations(rw, 2) if b not in adj[a])
    edge_free = sum(c * (c - 1) // 2 for c in nonedges.values())
    assert edge_free <= 24 * m * level ** 3
    assert load5 < vertex_cutoff

    def wit(u, v):
        return witness_from_pair(u, v, origin[frozenset((u, v))][1])
    wheel_edges = [[(w[0], w[i]) for i in range(1, s + 1)] +
                   [(w[i], w[i % s + 1]) for i in range(1, s + 1)] for w in wheels]
    pool_sigs = []
    hub_mu = 0
    for ci, rw in enumerate(rows):
        assert {frozenset((rw[i], rw[j])) for i, j in graph_edges} == \
            {frozenset((a, b)) for a in rw for b in adj[a]}
        sigs = []
        for w, we in zip(wheels, wheel_edges):
            A = [rw[i] for i in w]
            assert is_odd_wheel(A, adj, r)
            sg = frozenset(wit(rw[i], rw[j]) for i, j in we)
            assert len(sg) == 2 * s
            sigs.append(sg)
        assert len(set(sigs)) == len(wheels) == t ** s
        hub_mu = max(hub_mu, len(set(sigs)))
        pool = ci // copies
        if ci % copies == 0:
            pool_sigs.append(sigs)
            if pool > 0:
                assert not set(sigs) & set().union(*map(set, pool_sigs[:-1]))
        else:
            assert sigs == pool_sigs[pool]
    n_sig = len(set().union(*map(set, pool_sigs)))
    assert n_sig == pools * t ** s
    sum_nu = n_sig * copies
    log(f"| {name} | {len(live)} | {delta} | {len(rows)} | {t**s} | **{hub_mu}** | "
        f"{hub_mu / level:.2f} | {n_sig} | {sum_nu} | {steps} |")
    print(f"  {name}: sites={len(host)} span={offsets[-1]} steps={steps} "
          f"{time.time()-t0:.1f}s", file=sys.stderr, flush=True)


# ---------- Part 2 ----------

def k_of(level, table, t, r):
    _, _, _, t4, _ = thresholds(level, table)
    n = (2 * r + 1) * t + 1
    offs = sidon_offsets(n) if n <= 400 else None
    if offs is None:                       # same formula as sigfold4.sidon_offsets, check skipped
        p = sigfold4.least_prime(n)
        offs = tuple(2 * p * i + (i * i) % p for i in range(n))
    e = (2 * r + 1) * (t + t * t)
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
    k, m = lo, level ** 8
    assert k >= 1
    C = k * (2 * e + t4 * n)
    assert C <= 24 * m and 2 * k * e * level <= 12 * C
    q = k * (n * (n - 1) // 2 - e) * (t4 * (t4 - 1) // 2)
    assert q <= 24 * m * level ** 3
    return k


def part2(log):
    log("| L | table | mu_hub r=2 | r=3 | r=4 | best r | t | a=2r+2 | best mu_hub | log(mu)/L "
        "| k(L,best r) | k t^(2r+1) T / L^8 |")
    log("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for level in (15, 21, 50, 100, 200, 500, 1000):
        for table in ("ordinary", "final"):
            _, _, _, t4, _ = thresholds(level, table)
            mus = {}
            r = 2
            while (level - 1) // (2 * r + 1) >= 1:
                t = t_max(r, level, table)
                assert t == (level - 1) // (2 * r + 1)          # rule 1 binds
                assert not stop_ok(t + 1, r, level, table)
                mus[r] = (t ** (2 * r + 1), t)
                r += 1
            rb = max(mus, key=lambda x: mus[x][0])
            mu, t = mus[rb]
            k = k_of(level, table, t, rb)
            ratio = Fraction(k * mu * t4, level ** 8)

            def fmt(x):
                return str(x) if x < 10 ** 12 else f"{x:.3e}"
            log(f"| {level} | {table} | {fmt(mus[2][0])} | {fmt(mus[3][0])} | {fmt(mus[4][0])} "
                f"| {rb} | {t} | {2*rb+2} | {fmt(mu)} | {ln(mu)/level:.3f} | {k} "
                f"| {float(ratio):.3g} |")


# ---------- Part 3: sharpened SIGFOLD2 count ----------

def part3(log):
    """Fuss-Catalan FC(D, j) = C(Dj, j)/((D-1)j+1) = C(Dj, j-1)/j <= e (e D)^(j-1)."""
    from math import comb, log as lg
    worst = None
    for D in range(2, 61):
        for j in range(1, 41):
            num = comb(D * j, j)
            assert num % ((D - 1) * j + 1) == 0
            fc = num // ((D - 1) * j + 1)
            assert fc * j == comb(D * j, j - 1)
            slack = 1 + (j - 1) * (1 + lg(D)) - lg(fc)       # log(e (eD)^(j-1) / FC)
            assert slack > 0
            worst = slack if worst is None else min(worst, slack)
    log(f"FC(D,j) = C(Dj,j-1)/j <= e(eD)^(j-1) checked for 2 <= D <= 60, 1 <= j <= 40 "
        f"(min log-slack {worst:.4f})")


def main():
    lines = []

    def log(s=""):
        lines.append(s)
        print(s, flush=True)

    start = time.time()
    log("# SIGFOLD6 (t-161403c892): blown-up odd wheels B_{t,r}, mu >= t^(2r+1)")
    log()
    log("## Part 0: W_{2r+1} is not h-perfect (exact, x = 1/3)")
    log()
    part0(log)
    log()
    log("## Part 1: replays through reach_fastrefine.refine (ordinary table, T = L^2 copies)")
    log()
    log("| row | live | Delta | copies | hub W per copy | mu_hub | mu_hub/L | signatures N "
        "| sum nu_s (W subfamily) | steps |")
    log("|---|---|---|---|---|---|---|---|---|---|")
    row(log, 15, "ordinary", 1, 2, 3)
    row(log, 19, "ordinary", 1, 2, 4)
    log()
    log("Control row (r = 3, t = 2 = t_max(14) + 1; rule 1 fails, rule 5 holds):")
    log()
    row(log, 14, "ordinary", 1, 2, 3)
    log()
    log("## Part 2: arithmetic, both tables (every r with t_max >= 1 checked)")
    log()
    part2(log)
    log()
    log("## Part 3: the sharpened tree count (exact integers, float log-slack)")
    log()
    part3(log)
    print(f"total {time.time()-start:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
