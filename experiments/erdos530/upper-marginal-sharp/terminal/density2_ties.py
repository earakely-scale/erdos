"""Tie-order replays for DENSITY2's one-block wheel pools (Erdős #530).

The final refinement is replayed with the census update rules and a chooser for the candidate
within each rule: "lex" (the census order, min), "revlex" (max) or "seed:<s>" (uniform choice
among the eligible candidates at every step, from random.Random(s)).

Two layouts are replayed.
* "dummy": density2.py's host unchanged (records and dummies inside the quadratic block).
  Wheel edge pairs and dummy pairs reach T there, so a non-lex order may query one of them.
* "helper": the repaired layout of DENSITY2_TIES.md. The wheel block holds only the w wheels.
  Each record pair (u, v) of length d sits in its own record block with 2K-1 helper pairs
  (u - 64j, v + 64j), and the record blocks lie below the wheel block. Only the record pairs reach T.
Default runs (no arguments) write density2_ties.log. density2.py and reach_fastrefine.py are imported
unchanged, so their own outputs do not change.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
from reach_fastrefine import additive_quads, refine, thresholds
from sidon import is_sidon
import density2
from density2 import D, WHEEL_EDGES, next_prime, scales_for

SLOT = 2 * D[-1] + 1     # 63
STEP = 64                # helper spacing: a multiple of 64 is never a difference of D


class Refiner:
    """The census refinement (reach_fastrefine.refine) with a pluggable choice within each rule.

    The additive four-sets and their pair and vertex indices are built once per host and shared
    by all orders; every run starts from fresh counters."""

    def __init__(self, C, I, L, table):
        self.C, self.I, self.L = sorted(C), set(I), L
        self.th = thresholds(L, table)
        self.quads = additive_quads(self.C)
        by_pair = defaultdict(list)
        by_vert = defaultdict(list)
        for i, (a, b, c, d) in enumerate(self.quads):
            for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
                by_pair[p].append(i)
            for v in (a, b, c, d):
                by_vert[v].append(i)
        self.by_pair, self.by_vert = by_pair, by_vert

    def run(self, order):
        T1, T2, T3, T4, T5 = self.th
        I, quads, by_pair, by_vert = self.I, self.quads, self.by_pair, self.by_vert
        if order == "lex":
            choose = min
        elif order == "revlex":
            choose = max
        else:
            rng = Random(int(order.split(":")[1]))
            choose = lambda S: rng.choice(sorted(S))
        U = set(self.C)
        F = []
        adj = {v: set() for v in self.C}
        origin = {}
        triples = set()
        alive = [True] * len(quads)
        pair_q = {p: len(js) for p, js in by_pair.items()}
        vert_q = {v: len(js) for v, js in by_vert.items()}
        el4 = {p for p, c in pair_q.items() if c >= T4}
        el5 = {v for v, c in vert_q.items() if c >= T5}
        initial_el4 = set(el4)
        pair_t, vert_t = Counter(), Counter()
        el1, el2, el3 = set(), set(), set()
        trace = []

        def kill(i):
            if not alive[i]:
                return
            alive[i] = False
            a, b, c, d = quads[i]
            for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
                pair_q[p] -= 1
                if pair_q[p] < T4: el4.discard(p)
            for v in (a, b, c, d):
                vert_q[v] -= 1
                if vert_q[v] < T5: el5.discard(v)

        def drop_triple(t):
            triples.discard(t)
            for p in combinations(sorted(t), 2):
                pair_t[p] -= 1
                if pair_t[p] < T2: el2.discard(p)
            for v in t:
                vert_t[v] -= 1
                if vert_t[v] < T3: el3.discard(v)

        def add_triple(t):
            if t in triples:
                return
            triples.add(t)
            for p in combinations(sorted(t), 2):
                pair_t[p] += 1
                if pair_t[p] >= T2: el2.add(p)
            for v in t:
                vert_t[v] += 1
                if vert_t[v] >= T3: el3.add(v)
            a, b, c = sorted(t)
            for i in by_pair[(a, b)]:
                if alive[i] and c in quads[i]:
                    kill(i)

        def remove(v):
            U.discard(v)
            for z in adj[v]:
                adj[z].discard(v)
                if len(adj[z]) < T1: el1.discard(z)
            adj[v] = set()
            el1.discard(v)
            for t in [t for t in triples if v in t]:
                drop_triple(t)
            for i in by_vert[v]:
                if alive[i]: kill(i)

        def record(vs):
            for v in vs:
                F.append(v)
                remove(v)

        def add_edge(a, b, tag):
            if a == b or a not in U or b not in U or b in adj[a]:
                return
            adj[a].add(b); adj[b].add(a)
            for z in (a, b):
                if len(adj[z]) >= T1: el1.add(z)
            origin[frozenset((a, b))] = tag
            for t in [t for t in triples if a in t and b in t]:
                drop_triple(t)
            for i in by_pair[(min(a, b), max(a, b))]:
                if alive[i]: kill(i)

        while True:
            if el1:
                v = choose(el1); trace.append((1, v))
                if v in I:
                    nb = list(adj[v]); record([v])
                    for z in nb: remove(z)
                else:
                    remove(v)
                continue
            if el2:
                P = choose(el2); trace.append((2, P))
                if set(P) <= I:
                    thirds = [next(iter(t - set(P))) for t in triples if set(P) <= t]
                    record(P)
                    for z in thirds: remove(z)
                else:
                    add_edge(*P, tag='2no')
                continue
            if el3:
                v = choose(el3); trace.append((3, v))
                if v in I:
                    comps = [tuple(sorted(t - {v})) for t in triples if v in t]
                    record([v])
                    for a, b in comps: add_edge(a, b, tag=('3yes', v))
                else:
                    remove(v)
                continue
            if el4:
                P = choose(el4); trace.append((4, P))
                if set(P) <= I:
                    comps = [tuple(x for x in quads[i] if x not in P) for i in by_pair[P] if alive[i]]
                    record(P)
                    for a, b in comps: add_edge(a, b, tag=('4yes', P))
                else:
                    add_edge(*P, tag='4no')
                continue
            if el5:
                v = choose(el5); trace.append((5, v))
                if v in I:
                    comps = [frozenset(x for x in quads[i] if x != v) for i in by_vert[v] if alive[i]]
                    record([v])
                    for t in comps: add_triple(t)
                else:
                    remove(v)
                continue
            break
        E = {frozenset((a, b)) for a in U for b in adj[a]}
        live_quads = [quads[i] for i in range(len(quads)) if alive[i]]
        return dict(U=U, adj=adj, F=F, E=E, origin=origin, trace=trace, initial_el4=initial_el4,
                    live_quads=live_quads)


def wheel_family(g, w):
    """w distinct quadratic positions Y*i + (i*i mod p) with Y = ceil(2p/g) and K = 2g - 1."""
    p = next_prime(w)
    while True:
        Y = -(-2 * p // g)
        K = 2 * ((2 * p - 2) // Y) + 1
        c = sorted({Y * i + i * i % p for i in range(p)})
        if len(c) >= w and K == 2 * g - 1:
            return c[:w], p, Y, K
        p = next_prime(p + 1)


def make_helper_host(level, table, g, pools=1):
    """The repaired layout: record blocks with 2K-1 helper pairs each, below a wheel-only block."""
    T = thresholds(level, table)[3]
    K = 2 * g - 1
    hh = 2 * K - 1                       # helper pairs per record
    w = T - hh
    c, p, Y, K = wheel_family(g, w)
    W = SLOT * max(c) + D[-1]            # wheel block width (c starts at 0)
    WE = [tuple(sorted(e)) for e in WHEEL_EDGES]
    lengths = [D[y] - D[x] for x, y in WE]
    assert len(set(lengths)) == 10 and all(0 < d <= D[-1] for d in lengths)
    qh = next_prime(hh + 1)
    B = [2 * qh * j + j * j % qh for j in range(hh + 1)]   # Sidon, B[0] = 0: helper offsets STEP*B[j]
    assert B[0] == 0 and is_sidon(B)
    bw = D[-1] + 2 * STEP * max(B)       # record block width bound
    Rr = 2 * bw + 1
    A = [0, 1, 6, 10, 23, 26, 34, 41, 53, 55]               # optimal 10-mark Golomb ruler: Sidon with doubles
    assert is_sidon(A)
    rho = Rr * max(A) + bw               # region width bound
    omega = max(W, rho) + rho + 1        # wheel block offset: > W + rho and > 2 rho
    W0 = omega + W                       # unscaled pool width
    scales = scales_for(pools, W0)
    R = 2 * W0 * scales[-1] + 1
    q = next_prime(pools)
    block_index = [2 * q * i + i * i % q for i in range(pools)]
    assert is_sidon(block_index)
    marks, helpers, rows, kind = [], [], [], {}
    for b, (s, a) in enumerate(zip(scales, block_index)):
        site = lambda x: 1 + R * a + s * x
        for e, d in enumerate(lengths):
            u = Rr * A[e] + STEP * max(B)
            marks.append((site(u), site(u + d)))
            kind[site(u)] = kind[site(u + d)] = ("record", b, e)
            for j in range(1, hh + 1):
                pr = (site(u - STEP * B[j]), site(u + d + STEP * B[j]))
                helpers.append(pr)
                kind[pr[0]] = kind[pr[1]] = ("helper", b, e)
        for pos in c:
            r = tuple(site(omega + SLOT * pos + D[x]) for x in range(6))
            rows.append(r)
            for x, v in enumerate(r):
                kind[v] = ("wheel", b, pos)
    host = set(kind)
    assert len(host) == 2 * (len(marks) + len(helpers)) + 6 * len(rows)
    target = {v for pr in marks for v in pr}
    assert is_sidon(target) and min(host) >= 1
    return dict(T=T, w=w, K=K, hh=hh, B=B, c=c, p=p, Y=Y, marks=marks, helpers=helpers, rows=rows,
                host=host, kind=kind, target=target, W=W, rho=rho, omega=omega, W0=W0, pools=pools,
                scales=scales)


def pair_load_table(host):
    pts = sorted(host)
    hs = set(pts)
    nsum, ndiff = Counter(), Counter()
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            nsum[a + b] += 1
            ndiff[b - a] += 1

    def load(a, b):
        return nsum[a + b] - 1 + ndiff[b - a] - 1 - (2 * b - a in hs) - (2 * a - b in hs)
    return load, pts


def check_helper_loads(H):
    """Initial pair loads: records exactly T; every other pair below T, split by kind."""
    T, K, kind = H["T"], H["K"], H["kind"]
    load, pts = pair_load_table(H["host"])
    marks = {frozenset(pr) for pr in H["marks"]}
    wheel_edge = {frozenset((r[i], r[j])) for r in H["rows"] for i, j in WHEEL_EDGES}
    mx = Counter()
    for i, a in enumerate(pts):
        ka = kind[a]
        for b in pts[i + 1:]:
            ld = load(a, b)
            pr = frozenset((a, b))
            kb = kind[b]
            if pr in marks:
                assert ld == T, (a, b, ld)
                continue
            if ka[0] == kb[0] == "wheel" and ka[1:] == kb[1:]:
                cls = "wheel edge" if pr in wheel_edge else "wheel nonedge"
            elif ka[0] == kb[0] == "wheel":
                cls = "two positions"
            elif ka[0] != "wheel" and kb[0] != "wheel":
                cls = "record region"
            else:
                cls = "wheel-region"
            mx[cls] = max(mx[cls], ld)
            assert ld < T, (a, b, ld, cls)
    w = H["w"]
    assert mx["wheel edge"] <= w + 2 * (K - 1) == T - 1
    assert mx["wheel nonedge"] <= w - 1 + 2 * (K - 1)
    return mx


def wheel_cert_ok(rows, adj):
    for r in rows:
        expected = {frozenset((r[i], r[j])) for i, j in WHEEL_EDGES}
        actual = {frozenset((a, b)) for a in r for b in adj[a]}
        if actual != expected or census.atoms(r, adj) != [set(r)]:
            return False
        if census.wheel_point(r[:5], r[5], adj) != (Fraction(12, 5), 2):
            return False
    return True


def end_stats(res, level, table):
    V = thresholds(level, table)[4]
    adj = res["adj"]
    vload = Counter()
    edge_free = 0
    for q4 in res["live_quads"]:
        if all(b not in adj[a] for a, b in combinations(q4, 2)):
            edge_free += 1
            vload.update(q4)
    return edge_free, max(vload.values(), default=0), V


def orders(n_seeds):
    return ["lex", "revlex"] + [f"seed:{s}" for s in range(1, n_seeds + 1)]


def replay_helper(level, table, g, pools=1, n_seeds=10):
    t0 = time.time()
    H = make_helper_host(level, table, g, pools)
    T, w, K, hh = H["T"], H["w"], H["K"], H["hh"]
    mx = check_helper_loads(H)
    ref = Refiner(H["host"], H["target"], level, table)
    m = level ** 8
    assert 1 <= min(H["host"]) and max(H["host"]) <= m * m
    print(f"helper L={level} table={table} g={g} pools={pools} T={T} K={K} helpers/record={hh} w={w} "
          f"p={H['p']} Y={H['Y']} wheel_block={H['W']} region={H['rho']} pool_width={H['W0']} "
          f"max_site={max(H['host'])} |U|={len(H['host'])} initial_quads={len(ref.quads)}", flush=True)
    print("  max initial loads: " + " ".join(f"{k.replace(' ', '_')}={v}" for k, v in sorted(mx.items()))
          + f" (<T={T}; records =T)", flush=True)
    base = None
    marks = H["marks"]
    lengths = {b - a: (a, b) for a, b in marks}
    helper_of = {frozenset(pr): mk for mk in marks for pr in H["helpers"]
                 if pr[0] + pr[1] == mk[0] + mk[1]}
    components = {frozenset(x) for x in H["rows"]} | {frozenset(pr) for pr in H["helpers"]}
    for od in orders(n_seeds):
        res = ref.run(od)
        assert res["initial_el4"] == {tuple(pr) for pr in marks}
        assert all(r[0] == 4 for r in res["trace"]) and len(res["trace"]) == len(marks)
        assert {r[1] for r in res["trace"]} == set(marks)
        assert sorted(res["F"]) == sorted(H["target"])
        assert {frozenset(x) for x in census.components(res["U"], res["adj"])} == components
        for e in res["E"]:
            a, b = sorted(e)
            tag = res["origin"][e]
            assert tag[0] == "4yes"
            if e in helper_of:
                assert tag[1] == helper_of[e]
            else:
                assert tag[1] == lengths[b - a]
        assert wheel_cert_ok(H["rows"], res["adj"])
        edge_free, maxv, V = end_stats(res, level, table)
        assert maxv < V and edge_free <= 24 * m * level ** 3
        t = len(H["rows"])
        key = (frozenset(res["E"]), frozenset(res["U"]), t, edge_free, maxv)
        if base is None:
            base = key
            # the generic refiner agrees with the accepted census refiner on the lex order
            U2, adj2, F2, E2, origin2, steps2, nq2 = refine(H["host"], H["target"], level, table=table)
            assert U2 == res["U"] and E2 == res["E"] and F2 == res["F"] and origin2 == res["origin"]
        same = key == base
        assert same
        print(f"  order={od}: queries={len(res['trace'])} first={res['trace'][0][1]} |E|={len(res['E'])} "
              f"t={t} edge_free={edge_free} max_end_vertex_load={maxv}<V={V} same_as_lex={same}", flush=True)
    print(f"  all {2 + n_seeds} orders give the same edge set, live set and t={len(H['rows'])}=k(T-2K+1)", flush=True)
    print(f"time {time.time() - t0:.0f}s", file=sys.stderr, flush=True)


def replay_dummy(level, table, g, pools=1, n_seeds=10):
    """density2.py's unmodified host under other tie orders: report every order that differs from lex."""
    t0 = time.time()
    H = density2.make_host(level, table, g, 4 * (g - 1), pools)
    ref = Refiner(H["host"], H["target"], level, table)
    marks = {tuple(pr) for pr in H["marks"]}
    base = None
    print(f"dummy L={level} table={table} g={g} pools={pools} T={H['T']} w={H['w']} h={4 * (g - 1)} "
          f"initial_quads={len(ref.quads)}", flush=True)
    for od in orders(n_seeds):
        res = ref.run(od)
        el4 = res["initial_el4"]
        rec = [r for r in res["trace"] if r[0] == 4 and r[1] in marks]
        no4 = [r for r in res["trace"] if r[0] == 4 and r[1] not in marks]
        live_marks = sum(1 for a, b in marks if a in res["U"])
        good = sum(1 for r in H["rows"] if wheel_cert_ok([r], res["adj"]))
        key = frozenset(res["E"]), frozenset(res["U"])
        if base is None:
            base = key
        print(f"  order={od}: initially_eligible={len(el4)} (marks {len(marks & el4)}) queries={len(res['trace'])} "
              f"record_yes={len(rec)} non_target_no={len(no4)} first={res['trace'][0]} marks_left_live={live_marks} "
              f"|E|={len(res['E'])} certified_wheels={good}/{len(H['rows'])} same_as_lex={key == base}", flush=True)
    print(f"time {time.time() - t0:.0f}s", file=sys.stderr, flush=True)


HELPER_RUNS = [  # (level, table, g, pools)
    (6, "ordinary", 2, 1), (8, "ordinary", 2, 1), (8, "ordinary", 2, 2),
    (6, "final", 4, 1), (7, "final", 4, 1),
]
DUMMY_RUNS = [(6, "ordinary", 2, 1), (6, "final", 4, 1)]

if __name__ == "__main__":
    args = sys.argv[1:]
    if args:
        fn = replay_helper if args[0] == "helper" else replay_dummy
        fn(int(args[1]), args[2], int(args[3]), int(args[4]) if len(args) > 4 else 1,
           int(args[5]) if len(args) > 5 else 10)
    else:
        for level, table, g, pools in DUMMY_RUNS:
            replay_dummy(level, table, g, pools)
        for level, table, g, pools in HELPER_RUNS:
            replay_helper(level, table, g, pools)
        print("Every helper-layout order gives the same graph; dummy-layout differences are listed above.")
