"""SIGFOLD5 (Erdos #530, BOUND P8l, t-2c30b7fd7a): mu / L -> infinity on terminal outputs.

The copy graph is the blown-up five-wheel B_t: hub 0, rim parts P_0..P_4 of t vertices each
(part i = 1+i*t .. (i+1)*t), hub adjacent to all 5t rim vertices, P_i complete to P_{i+1 mod 5},
no other edges.  n = 5t+1 vertices, e = 5t + 5t^2 edges, hub degree 5t, rim degree 2t+1.
Choosing one vertex per part gives t^5 induced W5's through the hub, pairwise sharing the hub
and (when they agree on two consecutive parts) edges and triangles.

B_t is laid out exactly as SIGFOLD4 lays out G_h (sigfold4.make_host: Erdos-Turan Sidon sites,
DENSITY's helper-free blocks), and the unchanged reach_fastrefine.refine is run.

Part 1 (exact replay, ordinary table, T = L^2 copies): asserts the output is exactly the copies,
steps = k*e + 1, every edge has its own rule-4 Yes witness, (T0)-(T2) and the rule-5 load in
the form sigfold4.row asserts them, Delta = 5t < L; enumerates the t^5 hub W5's of every copy,
asserts each is an induced W5 (sigfold.is_w5), that their t^5 ten-element signatures are
pairwise distinct inside a copy and equal across the copies of one pool, and so
mu >= mu_hub = t^5 > L.  It also reports sum_sigma nu_sigma over this W5 subfamily (= k t^5 T).
Control row t = t_max(L)+1: asserts the output is NOT the clean copies.
Part 2 (exact arithmetic, both tables, L <= 1000): t_max(L), the largest pool count k(L) with
max site <= L^16 (sigfold4.max_site, exact), (T0)/(T2) in closed form, and the ratio
k t^5 T / m with m = L^8.

Imports sigfold4.py (and through it sigfold.py, sigfold2.py, density.py, reach_fastrefine.py,
census.py, sidon.py) unchanged.  Deterministic log on stdout; timing on stderr; refuses to run
without assertions.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold4                                        # noqa: E402  (sets sys.path)
from sigfold4 import sidon_offsets, make_host, max_site  # noqa: E402
from sigfold import census, refine, thresholds, witness_from_pair, A_edges, is_w5  # noqa: E402


def blown_wheel(t):
    parts = [list(range(1 + i * t, 1 + (i + 1) * t)) for i in range(5)]
    edges = [(0, v) for p in parts for v in p]
    for i in range(5):
        edges += [(u, v) for u in parts[i] for v in parts[(i + 1) % 5]]
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) == 5 * t + 5 * t * t
    wheels = [(0,) + c for c in product(*parts)]
    return edges, parts, wheels


def stop_ok(t, level, table):
    """rule 1: hub degree 5t < L; rule 5: rim residual load (5t - (2t+1))(T-1) < V."""
    t1, _, _, t4, t5 = thresholds(level, table)
    return 5 * t < t1 and (3 * t - 1) * (t4 - 1) < t5


def t_max(level, table):
    t = 0
    while stop_ok(t + 1, level, table):
        t += 1
    return t


def row(log, level, table, pools, t):
    degree_cutoff, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    order = 5 * t + 1
    graph_edges, parts, wheels = blown_wheel(t)
    offsets = sidon_offsets(order)
    copies = cutoff
    host, target, marks, rows = make_host(pools, copies, offsets, graph_edges)
    t0 = time.time()
    live, adj, record, edges, origin, steps, _ = refine(host, target, level, table=table)
    live = set(live)
    name = f"t={t} L={level} {table}, {pools} pool{'s' if pools > 1 else ''}"
    degrees = Counter(v for e in graph_edges for v in e)
    load5 = (order - 1 - min(degrees.values())) * (copies - 1)
    expect = stop_ok(t, level, table)
    copy_sites = {v for r in rows for v in r}
    clean = (record == [v for pair in marks for v in pair] and live == copy_sites)
    if not expect:
        assert not clean
        kept = sum(1 for r in rows if set(r) <= live)
        log(f"| {name} (control) | 5t={5*t} vs L={degree_cutoff}; (3t-1)(T-1)={load5} vs V="
            f"{vertex_cutoff} | steps={steps} | record={len(record)} (marks {2*len(marks)}) "
            f"| live={len(live)} of {len(copy_sites)} copy sites | intact copies={kept} of "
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
    assert delta == max(degrees.values()) == 5 * t < degree_cutoff
    nonedges = Counter()
    for r in rows:
        nonedges.update(b - a for a, b in combinations(r, 2) if b not in adj[a])
    edge_free = sum(n * (n - 1) // 2 for n in nonedges.values())
    assert edge_free <= 24 * m * level ** 3
    assert load5 < vertex_cutoff

    edge_wit = {}
    for v in live:
        for u in adj[v]:
            if u > v:
                e = frozenset((u, v))
                edge_wit[e] = witness_from_pair(u, v, origin[e][1])
    pool_sigs = []
    hub_mu = 0
    for ci, r in enumerate(rows):
        assert {frozenset((r[i], r[j])) for i, j in graph_edges} == \
            {frozenset((a, b)) for a in r for b in adj[a]}
        sigs = []
        for w in wheels:
            A = [r[i] for i in w]
            assert is_w5(A, adj)
            s = frozenset(edge_wit[e] for e in A_edges(A, edge_wit))
            assert len(s) == 10
            sigs.append(s)
        assert len(set(sigs)) == len(wheels) == t ** 5
        hub_mu = max(hub_mu, len(set(sigs)))
        pool = ci // copies
        if ci % copies == 0:
            pool_sigs.append(sigs)
            if pool > 0:
                assert not set(sigs) & set().union(*map(set, pool_sigs[:-1]))
        else:
            assert sigs == pool_sigs[pool]
    n_sig = len(set().union(*map(set, pool_sigs)))
    assert n_sig == pools * t ** 5
    sum_nu = n_sig * copies          # each class: one member per copy of its pool, disjoint
    log(f"| {name} | {len(live)} | {delta} | {len(rows)} | {t**5} | **{hub_mu}** | "
        f"{hub_mu / level:.2f} | {n_sig} | {len(rows)} | {sum_nu} | {sum_nu / len(rows):.0f} |")
    print(f"  {name}: sites={len(host)} span={offsets[-1]} steps={steps} "
          f"{time.time()-t0:.1f}s", file=sys.stderr, flush=True)


def asymptotics(log):
    log("| L | table | t_max | mu_hub = t^5 | mu_hub / L | span D0 | k(L) | t_copies = kT "
        "| k t^5 T / L^8 |")
    log("|---|---|---|---|---|---|---|---|---|")
    for level in (11, 16, 21, 50, 100, 200, 500, 1000):
        for table in ("ordinary", "final"):
            t1, _, _, t4, t5 = thresholds(level, table)
            t = t_max(level, table)
            assert t == (level - 1) // 5          # rule 1 binds in both tables
            assert not stop_ok(t + 1, level, table)
            n = 5 * t + 1
            offs = sidon_offsets(n) if n <= 400 else None
            if offs is None:                       # same formula, Sidon check skipped (too big)
                p = sigfold4.least_prime(n)
                offs = tuple(2 * p * i + (i * i) % p for i in range(n))
            e = 5 * t + 5 * t * t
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
            k = lo
            m = level ** 8
            if k >= 1:
                C = k * (2 * e + t4 * n)
                assert C <= 24 * m and 2 * k * e * level <= 12 * C
                q = k * (n * (n - 1) // 2 - e) * (t4 * (t4 - 1) // 2)
                assert q <= 24 * m * level ** 3
                assert (3 * t - 1) * (t4 - 1) < t5 and 5 * t < t1
            ratio = k * t ** 5 * t4 / m
            log(f"| {level} | {table} | {t} | {t**5} | {t**5/level:.1f} | {offs[-1]} | {k} "
                f"| {k*t4} | {ratio:.3g} |")


def main():
    lines = []

    def log(s=""):
        lines.append(s)
        print(s, flush=True)

    start = time.time()
    log("# SIGFOLD5 (t-2c30b7fd7a): blown-up five-wheel B_t on Sidon sites, mu >= t^5")
    log()
    log("## Part 1: replays through reach_fastrefine.refine (ordinary table, T = L^2 copies)")
    log()
    log("| row | live | Delta | copies | hub W5 per copy | mu_hub | mu_hub/L | signatures N "
        "| nu=tau | sum nu_s (W5 subfamily) | sum nu_s / nu |")
    log("|---|---|---|---|---|---|---|---|---|---|---|")
    row(log, 11, "ordinary", 1, 2)
    row(log, 11, "ordinary", 2, 2)
    row(log, 16, "ordinary", 1, 3)
    log()
    log("Control rows (t = t_max(L) + 1):")
    log()
    row(log, 10, "ordinary", 1, 2)
    log()
    log("## Part 2: arithmetic, both tables")
    log()
    asymptotics(log)
    print(f"total {time.time()-start:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
