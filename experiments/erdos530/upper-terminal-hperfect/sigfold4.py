"""SIGFOLD4 (Erdos #530, BOUND P8k, t-7783dad228): mu = h(L) -> infinity via Sidon sites.

SIGFOLD3 glues h five-wheels at one rim vertex (G_h, 5h+1 vertices, 10h edges, glue degree
3h) and lays G_h out with DENSITY's sites 2^i - 1, so h = O(log m).  Here the sites are the
Erdos-Turan Sidon set a_i = 2p*i + (i^2 mod p) (p the least prime >= 5h+1), span < 2p(5h+1),
and everything else is DENSITY's helper-free layout (record blocks first, Sidon block
indices, scales b(k-1)+1+j with b = span, radix 2*b*max_scale + 1).

Part 1 (exact replay): the unchanged refiner reach_fastrefine.refine on these hosts.  On the
rows with h <= h_max(L) it asserts the output is exactly the k*T copies, every edge has its
own rule-4 Yes witness, (T0)-(T2) and the rule-5 load as density.replay asserts them, each
copy splits (census.atoms) into exactly h W5 atoms meeting only in the glue vertex with
pairwise disjoint 10-element signatures, and via sigfold2.analyse N = h*k and mu = h.
On the control rows (h = h_max(L) + 1) it asserts the output is NOT the copies and reports
what the refiner did instead.
Part 2 (exact arithmetic): for L up to 400 the closed-form bounds of SIGFOLD4.md section 2,
the Sidon property of the offsets, and max site <= L^16 for the pool count k(L) used there.

Imports sigfold.py, sigfold2.py, density.py, reach_fastrefine.py, census.py, sidon.py
unchanged.  Deterministic log on stdout; timing on stderr; refuses to run without assertions.
"""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold2                                        # noqa: E402  (sets sys.path)
from sigfold import census, refine, thresholds, witness_from_pair, A_edges, is_w5  # noqa: E402
from sidon import is_sidon                             # noqa: E402


def least_prime(n):
    p = max(n, 2)
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


def sidon_offsets(n):
    """Erdos-Turan: a_i = 2p i + (i^2 mod p), 0 <= i < n, p the least prime >= n."""
    p = least_prime(n)
    offs = tuple(2 * p * i + (i * i) % p for i in range(n))
    assert list(offs) == sorted(offs) and is_sidon(offs)
    return offs


def glued(h):
    """G_h: wheels j = 0..h-1, rim 0, 5j+1..5j+4 (cyclic), hub 5j+5; glue vertex 0."""
    edges, wheels = [], []
    for j in range(h):
        rim = [0] + [5 * j + i for i in range(1, 5)]
        hub = 5 * j + 5
        edges += [(rim[i], rim[(i + 1) % 5]) for i in range(5)] + [(v, hub) for v in rim]
        wheels.append(rim + [hub])
    assert len(set(map(frozenset, edges))) == 10 * h
    return edges, wheels


def layout(pools, copies, offsets, graph_edges):
    """density.make_host (helper-free branch) with the site set `offsets` instead of 2^i - 1."""
    span = offsets[-1]
    scales = [span * (pools - 1) + 1 + j for j in range(pools)]
    radix = 2 * span * scales[-1] + 1
    block_count = pools * (len(graph_edges) + copies)
    prime = least_prime(block_count)
    indices = [2 * prime * i + i * i % prime for i in range(block_count)]
    return scales, radix, indices


def make_host(pools, copies, offsets, graph_edges):
    scales, radix, indices = layout(pools, copies, offsets, graph_edges)
    assert is_sidon(indices)
    starts = iter(1 + radix * i for i in indices)
    marks = []
    for scale in scales:
        for i, j in graph_edges:
            start = next(starts)
            marks.append((start, start + scale * abs(offsets[j] - offsets[i])))
    rows = []
    for scale in scales:
        for _ in range(copies):
            start = next(starts)
            rows.append(tuple(start + scale * x for x in offsets))
    host = {v for block in marks + rows for v in block}
    target = {v for pair in marks for v in pair} | {row[-1] for row in rows}
    assert len(host) == 2 * len(marks) + len(offsets) * len(rows)
    assert is_sidon(target)
    return host, target, marks, rows


def max_site(pools, copies, offsets, graph_edges):
    """max(host) of make_host, without building it (the last block is the last copy)."""
    span = offsets[-1]
    s_max = span * (pools - 1) + pools
    radix = 2 * span * s_max + 1
    block_count = pools * (len(graph_edges) + copies)
    prime = least_prime(block_count)
    i = block_count - 1
    return 1 + radix * (2 * prime * i + i * i % prime) + s_max * span


def h_max(level, table):
    """Largest h with 3h < L (rule 1) and (5h-3)(T-1) < V (rule 5)."""
    t1, _, _, t4, t5 = thresholds(level, table)
    h = 1
    while 3 * (h + 1) < t1 and (5 * (h + 1) - 3) * (t4 - 1) < t5:
        h += 1
    return h


def row(log, level, table, pools, h):
    degree_cutoff, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    order = 5 * h + 1
    graph_edges, wheels = glued(h)
    offsets = sidon_offsets(order)
    copies = cutoff
    host, target, marks, rows = make_host(pools, copies, offsets, graph_edges)
    live, adj, record, edges, origin, steps, _ = refine(host, target, level, table=table)
    live = set(live)
    name = f"h={h} L={level} {table}, {pools} pool{'s' if pools > 1 else ''}"
    degrees = Counter(v for e in graph_edges for v in e)
    load5 = (order - 1 - min(degrees.values())) * (copies - 1)
    expect = 3 * h < degree_cutoff and load5 < vertex_cutoff
    copy_sites = {v for r in rows for v in r}
    clean = (record == [v for pair in marks for v in pair] and live == copy_sites)
    if not expect:
        assert not clean
        kept = sum(1 for r in rows if set(r) <= live)
        log(f"| {name} (control) | 3h={3*h} vs L={degree_cutoff}; (5h-3)(T-1)={load5} vs V="
            f"{vertex_cutoff} | steps={steps} | record={len(record)} (marks {2*len(marks)}) "
            f"| live={len(live)} of {len(copy_sites)} copy sites | intact copies={kept} of "
            f"{len(rows)} | max deg={max((len(adj[v]) for v in live), default=0)} |")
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
    assert max(len(adj[v]) for v in live) == max(degrees.values()) == 3 * h < degree_cutoff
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
    atoms = []
    for r in rows:
        assert {frozenset((r[i], r[j])) for i, j in graph_edges} == \
            {frozenset((a, b)) for a in r for b in adj[a]}
        ws = sorted(sorted(r[i] for i in w) for w in wheels)
        got = sorted(sorted(A) for A in census.atoms(r, adj))
        assert got == ws, got
        sigs = []
        for w in ws:
            assert is_w5(w, adj)
            sigs.append(frozenset(edge_wit[e] for e in A_edges(w, edge_wit)))
            assert len(sigs[-1]) == 10
        for x, y in combinations(range(h), 2):
            assert set(ws[x]) & set(ws[y]) == {r[0]} and not sigs[x] & sigs[y]
        atoms += [tuple(w) for w in ws]
    N, mu = sigfold2.analyse(log, name, live, atoms, edge_wit, max(len(adj[v]) for v in live))
    assert N == h * pools and mu == h
    print(f"  {name}: sites={len(host)} span={offsets[-1]} max_site={max(host)} "
          f"t={len(rows)} quads(edge-free)={edge_free}", file=sys.stderr, flush=True)


def asymptotics(log):
    log("| L | table | h_max | 3h<L | (5h-3)(T-1) < V | p | span D0 | k(L) | max site / L^16 "
        "| t=kT | mu=h |")
    log("|---|---|---|---|---|---|---|---|---|---|---|")
    for level in (6, 7, 8, 12, 17, 25, 50, 100):
        for table in ("ordinary", "final"):
            t1, _, _, t4, t5 = thresholds(level, table)
            h = h_max(level, table)
            n = 5 * h + 1
            offs = sidon_offsets(n)
            assert offs[-1] < 2 * least_prime(n) * n <= 4 * n * n
            edges, _ = glued(h)
            # largest pool count with max site <= L^16 (binary search on the exact formula)
            lo, hi = 0, 1
            while max_site(hi, t4, offs, edges) <= level ** 16:
                lo, hi = hi, 2 * hi
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (mid, hi) if max_site(mid, t4, offs, edges) <= level ** 16 else (lo, mid)
            k = lo
            ms = max_site(k, t4, offs, edges) if k else 0
            ok1 = 3 * h < t1
            ok5 = (5 * h - 3) * (t4 - 1) < t5
            assert ok1 and ok5
            assert not (3 * (h + 1) < t1 and (5 * (h + 1) - 3) * (t4 - 1) < t5)
            if k:
                # (T0)-(T2) counts of the k-pool layout, closed form (DENSITY section "any fixed graph")
                e, m = 10 * h, level ** 8
                sites = k * (2 * e + t4 * n)
                assert sites <= 24 * m and 2 * k * e * level <= 12 * sites
                assert k * (n * (n - 1) // 2 - e) * (t4 * (t4 - 1) // 2) <= 24 * m * level ** 3
            log(f"| {level} | {table} | {h} | {ok1} | {ok5} | {least_prime(n)} | {offs[-1]} | {k} "
                f"| {ms / level ** 16:.3g} | {k * t4} | {h} |")


def main():
    def log(s=""):
        print(s, flush=True)

    log("# SIGFOLD4 (t-7783dad228): G_h (h five-wheels glued at a rim vertex) on Sidon sites")
    log()
    log("## Part 1: exact replays (unchanged reach_fastrefine.refine)")
    log()
    log("Columns as in sigfold2.log: live sites, max degree, atoms, max atom size a, signatures N,")
    log("local multiplicity mu, nu, tau (exact MILP), sum_sigma nu_sigma, w*, sum w_s nu_s,")
    log("w*(1+a(mu-1))nu, N w* nu.")
    log()
    log("| row | U | Delta | atoms | a | N | mu | nu | tau | sum nu_s | w* | sum w_s nu_s "
        "| w*(1+a(mu-1))nu | N w* nu |")
    log("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for level, table, pools, h in ((7, "ordinary", 1, 2), (12, "ordinary", 1, 3),
                                   (12, "ordinary", 2, 3)):
        assert h == h_max(level, table)
        row(log, level, table, pools, h)
    log()
    log("Asserted on every row above: output = the k*T copies (terminal, own rule-4 Yes witness")
    log("per edge), max degree 3h < L, (T0)-(T2) and rule-5 bounds as in density.replay; each copy")
    log("has exactly h atoms (census.atoms), all W5, pairwise meeting only in the glue vertex, with")
    log("pairwise disjoint 10-element signatures; N = h*k and mu = h; SIGFOLD2 chain.")
    log()
    log("Control rows, h = h_max(L) + 1 (asserted: the output is not the clean copies):")
    log()
    for level, table, pools, h in ((6, "ordinary", 1, 2), (12, "ordinary", 1, 4)):
        assert h == h_max(level, table) + 1
        row(log, level, table, pools, h)
    log()
    log("## Part 2: h_max(L), Sidon span and pool count k(L) with max site <= M = L^16")
    log()
    asymptotics(log)
    log()
    log("Asserted: h_max is the largest h with 3h < L and (5h-3)(T-1) < V; the offsets are Sidon")
    log("with span < 2p(5h+1) <= 4(5h+1)^2; k(L) is the largest pool count whose exact max site")
    log("(same formula as make_host) is <= L^16, and (T0), (T2) hold for it in closed form.")


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
