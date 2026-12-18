"""Replay one-block W5 pools with compressed quadratic positions in the final refinement.

Copies sit at c_i = Y*i + (i*i mod p), 0 <= i < N, with p >= N prime. With Y below 2p the
positions are no longer Sidon: K = 2*floor((2p-2)/Y) + 1 bounds the sum representations
by 2K, the difference representations by K and the three-term progressions centred at a
position by K - 1. Each record length gets h dummy pairs so that w = T - h copies suffice.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
from reach_fastrefine import additive_quads, refine, thresholds
from sidon import is_sidon
import density

D = (0, 1, 3, 7, 15, 31)
WHEEL_EDGES = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
EDGE_PAIRS = {frozenset(e) for e in WHEEL_EDGES}
NONEDGE_PAIRS = [(i, j) for i, j in combinations(range(6), 2) if frozenset((i, j)) not in EDGE_PAIRS]


def next_prime(x):
    x = max(x, 2)
    while any(x % d == 0 for d in range(2, isqrt(x) + 1)):
        x += 1
    return x


def family(compression, needed):
    """Quadratic positions Y*i + (i*i mod p), 0 <= i < p, with Y = ceil(2p/compression).

    Indices 0..9 give the record positions, which must form a Sidon set with doubles. The other
    positions are the distinct values above twice the largest record; the first `needed` are used."""
    p = next_prime(needed + 10)
    while True:
        Y = -(-2 * p // compression)
        K = 2 * ((2 * p - 2) // Y) + 1
        records = [Y * i + i * i % p for i in range(10)]
        assert len({x + y for x in records for y in records}) == comb(11, 2)
        rest = sorted({Y * i + i * i % p for i in range(10, p)} - set(records))
        rest = [x for x in rest if x > 2 * max(records)]
        if len(rest) >= needed:
            return records, rest[:needed], p, Y, K
        p = next_prime(p + 1)


def scales_for(pools, width):
    """One pool is unscaled; otherwise use consecutive primes above the unscaled block width."""
    if pools == 1:
        return [1]
    scales = [next_prime(width + 1)]
    while len(scales) < pools:
        scales.append(next_prime(scales[-1] + 1))
    return scales


def position_stats(c):
    """Exact maximal sum and difference representations and progressions per centre."""
    rplus = Counter(a + b for a in c for b in c)
    rminus = Counter(a - b for a in c for b in c if a != b)
    cs = set(c)
    centre = Counter()
    end = Counter()
    for a, b in combinations(c, 2):
        if (a + b) % 2 == 0 and (a + b) // 2 in cs:
            centre[(a + b) // 2] += 1
            end[a] += 1
            end[b] += 1
    return max(rplus.values()), max(rminus.values()), max(centre.values(), default=0), \
        max(end.values(), default=0), sum(centre.values())


def make_host(level, table, compression, dummies, pools=1):
    T = thresholds(level, table)[3]
    w = T - dummies
    records, rest, p, Y, K = family(compression, w + 10 * dummies)
    used = records + rest
    slot = 2 * D[-1] + 1
    width = slot * max(used) + D[-1]                      # unscaled block width
    scales = scales_for(pools, width)
    R = 2 * width * scales[-1] + 1
    q = next_prime(pools)
    block_index = [2 * q * i + i * i % q for i in range(pools)]
    assert is_sidon(block_index)
    marks, dummy_pairs, rows = [], [], []
    for s, a in zip(scales, block_index):
        base = 1 + R * a
        site = lambda c, x: base + s * (slot * c + D[x])
        WE = [tuple(sorted(e)) for e in WHEEL_EDGES]
        marks += [(site(c, i), site(c, j)) for c, (i, j) in zip(records, WE)]
        dpos = iter(rest[:10 * dummies])
        dummy_pairs += [(site(c, i), site(c, j)) for i, j in WE for c in
                        [next(dpos) for _ in range(dummies)]]
        rows += [tuple(site(c, x) for x in range(6)) for c in rest[10 * dummies:]]
    position = {}  # site -> (block, position), to split pair loads by kind
    for b, (s, a) in enumerate(zip(scales, block_index)):
        for c in used:
            for x in range(6):
                position[1 + R * a + s * (slot * c + D[x])] = (b, c)
    host = {v for pr in marks + dummy_pairs for v in pr} | {v for r in rows for v in r}
    assert len(host) == 2 * (len(marks) + len(dummy_pairs)) + 6 * len(rows)
    target = {v for pr in marks for v in pr}
    assert is_sidon(target)
    for b in range(pools):  # inside each block the record sites come first
        assert max(v for pr in marks[10 * b:10 * b + 10] for v in pr) < \
            min(v for pr in dummy_pairs[10 * dummies * b:10 * dummies * (b + 1)] for v in pr)
        assert max(v for pr in marks[10 * b:10 * b + 10] for v in pr) < min(rows[w * b])
    return dict(T=T, w=w, c=used, p=p, Y=Y, K=K, marks=marks, dummy_pairs=dummy_pairs, rows=rows,
                host=host, position=position, target=target, width=width, pools=pools, scales=scales)


def pair_loads(host):
    """Initial number of additive four-sets through every pair, via sums and differences."""
    pts = sorted(host)
    hs = set(pts)
    nsum = Counter()
    ndiff = Counter()
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            nsum[a + b] += 1
            ndiff[b - a] += 1

    def load(a, b):
        return nsum[a + b] - 1 + ndiff[b - a] - 1 - (2 * b - a in hs) - (2 * a - b in hs)
    return load, pts


def replay(level, table, compression, dummies, pools=1):
    H = make_host(level, table, compression, dummies, pools)
    T, w, rows, marks, dummy_pairs = H["T"], H["w"], H["rows"], H["marks"], H["dummy_pairs"]
    _, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    assert cutoff == T
    rp, rm, cm, em, n3 = position_stats(H["c"])
    K = H["K"]
    assert K == 2 * compression - 1 and dummies == 2 * (K - 1)
    assert rp <= 2 * K and rm <= K and cm <= K - 1
    # Initial pair loads: only marks, dummies and wheel edge pairs reach T.
    load, pts = pair_loads(H["host"])
    wheel_edge = {frozenset((r[i], r[j])) for r in rows for i, j in WHEEL_EDGES}
    designated = {frozenset(pr) for pr in marks + dummy_pairs}
    position = H["position"]
    max_other = max_inner = max_cross = 0  # all others; same-position nonedges; two positions
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            ld = load(a, b)
            if ld >= T:
                assert frozenset((a, b)) in designated or frozenset((a, b)) in wheel_edge, (a, b, ld)
            else:
                max_other = max(max_other, ld)
                if position[a] != position[b]:
                    max_cross = max(max_cross, ld)
                elif frozenset((a, b)) not in designated | wheel_edge:
                    max_inner = max(max_inner, ld)
    assert [load(*pr) for pr in marks] == [T] * len(marks)
    assert min(load(*pr) for pr in dummy_pairs) >= T
    del load, pts

    if pools > 1:  # blocks scaled by distinct primes above the width share no four-set
        block = len(H["host"]) // pools
        assert all(len(additive_quads(sorted(H["host"])[b * block:(b + 1) * block])) ==
                   len(additive_quads(sorted(H["host"])[:block])) for b in range(pools))
    result = refine(H["host"], H["target"], level, table=table)
    live, adj, record, edges, origin, steps, quad_count = result
    assert record == [v for pr in marks for v in pr]
    assert steps == len(marks) + 1
    components = rows + dummy_pairs
    assert live == {v for comp in components for v in comp}
    assert {frozenset(x) for x in census.components(live, adj)} == set(map(frozenset, components))
    lengths = {b - a: (a, b) for a, b in marks}
    assert len(lengths) == len(marks)
    per_mark = Counter()
    for e in edges:
        a, b = sorted(e)
        pr = lengths[b - a]
        assert origin[e] == ("4yes", pr)
        per_mark[pr] += 1
    assert per_mark == dict.fromkeys(marks, T)
    if pools > 1:
        assert quad_count == pools * len(additive_quads(sorted(H["host"])[:len(H["host"]) // pools]))
    for r in rows:
        expected = {frozenset((r[i], r[j])) for i, j in WHEEL_EDGES}
        actual = {frozenset((a, b)) for a in r for b in adj[a]}
        assert actual == expected and census.atoms(r, adj) == [set(r)]
        assert census.wheel_point(r[:5], r[5], adj) == (Fraction(12, 5), 2)
    # Edge-free four-sets at the end, with their vertex loads.
    vload = Counter()
    edge_free = 0
    for q4 in additive_quads(live):
        if all(b not in adj[a] for a, b in combinations(q4, 2)):
            edge_free += 1
            vload.update(q4)
    max_v = max(vload.values(), default=0)
    assert max_v < vertex_cutoff
    m = level ** 8
    assert 1 <= min(H["host"]) and max(H["host"]) <= m * m
    assert len(H["host"]) <= 24 * m and len(record) * level <= 12 * len(H["host"])
    assert max(len(adj[v]) for v in live) == 5 < level
    assert edge_free <= 24 * m * level ** 3
    t = len(rows)
    n_pos = len(H["c"])
    paper_v = 2 * (w - 1) + 14 * (K - 1) + 11 * (K - 1) * (n_pos - 1)
    assert 7 * K - 2 < T and max_cross <= 7 * K - 2 and max_inner <= w - 1 + 2 * (K - 1) and max_v <= paper_v
    sidon_max = max(density.make_host(pools, T)[0])  # DENSITY's helper-free host with T wheels per pool
    print(f"L={level} table={table} pools={pools} T={T} V={vertex_cutoff} compression={compression} "
          f"p={H['p']} Y={H['Y']} K={K} h={dummies} t={t} U={len(live)} F={len(record)} r={len(marks)}", flush=True)
    print(f"  positions: max={max(H['c'])} r+={rp}<=2K r-={rm}<=K centre3AP={cm}<=K-1 end3AP={em} "
          f"progressions={n3} pool_width={H['width']} max_site={max(H['host'])} density_max_site={sidon_max}", flush=True)
    print(f"  initial_quads={quad_count} max_undesignated_pair_load={max_other}<T "
          f"wheel_nonedge_load={max_inner}<=w-1+2(K-1)={w - 1 + 2 * (K - 1)} "
          f"two_position_load={max_cross}<=7K-2={7 * K - 2} "
          f"edge_free={edge_free}<=Q4={24 * m * level ** 3} max_end_vertex_load={max_v}<V "
          f"paper_vertex_bound={paper_v}{'<V' if paper_v < vertex_cutoff else '>=V'}", flush=True)
    return H


RUNS = [  # (level, table, compression, pools)
    (6, "ordinary", 2, 1), (8, "ordinary", 2, 1), (12, "ordinary", 3, 1), (16, "ordinary", 4, 1),
    (8, "ordinary", 2, 2), (6, "final", 4, 1), (6, "final", 8, 1), (7, "final", 4, 1),
]

if __name__ == "__main__":
    args = sys.argv[1:]
    if args:
        replay(int(args[0]), args[1], int(args[2]), int(args[3]), int(args[4]) if len(args) > 4 else 1)
    else:
        for level, table, g, pools in RUNS:
            replay(level, table, g, 4 * (g - 1), pools)
        print("All pair loads, edge origins, atom certificates and end loads verified.")
