"""Non-dilation pools for DENSITY2_TIES's helper layout (Erdős #530, BOUND part P6a).

DENSITY2_TIES separates its k pools by scaling pool j by the j-th prime above the pool width.
Here no pool is scaled. Instead every pool is drawn at random from a seed:

* its own six-site label ruler D_j (0 in it, Sidon with doubles, inside [0, S]); the 15 positive
  differences of different pools are pairwise disjoint, so a short difference names its pool;
* its own w wheel positions, a uniform random w-subset of range(P) (no quadratic family);
* the record region of DENSITY2_TIES with D_j in place of D, helper step STEP = S + 1, and its own
  random Sidon-with-doubles block index set A_j in place of the Golomb ruler; the 190 target
  differences of different pools are pairwise disjoint, so the target is Sidon.

Pools sit at 1 + R*a_j with Erdős–Turán indices a_j and R = 2*max(width) + 1, unscaled.
P is the smallest value on a geometric grid for which every load assertion holds.

Run with no arguments for the default rows (writes density4_random.log via the shell); per-row
times go to stderr so the log is deterministic.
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
from reach_fastrefine import additive_quads, thresholds
from sidon import is_sidon
from density2 import WHEEL_EDGES, next_prime
import density2_ties
from density2_ties import Refiner, wheel_cert_ok, end_stats, orders



def diffs(D):
    return {D[y] - D[x] for x, y in combinations(range(6), 2)}


def draw_labels(rng, S, used):
    """A random 6-set {0 < ... <= S'}, Sidon with doubles, with differences disjoint from `used`.
    S' starts at S and grows by 8 after every 20000 failed draws."""
    while True:
        for _ in range(20000):
            D = [0] + sorted(rng.sample(range(1, S + 1), 5))
            if len({a + b for a in D for b in D}) != 21:
                continue
            ds = diffs(D)
            if len(ds) == 15 and not (ds & used):
                return D
        S += 8


def draw_region(rng, Rr, offs, lengths, tused):
    """A random 10-subset A of range(Z), Sidon with doubles, whose record-mark differences avoid
    `tused` (the target differences of earlier pools). Z starts at 56 and grows by 8."""
    Z = 56
    while True:
        for _ in range(20000):
            A = sorted(rng.sample(range(Z), 10))
            if len({a + b for a in A for b in A}) != 55:
                continue
            sites = sorted(x for e, d in enumerate(lengths) for x in (Rr * A[e] + offs, Rr * A[e] + offs + d))
            td = {b - a for a, b in combinations(sites, 2)}
            if len(td) == 190 and not (td & tused):
                tused |= td
                return A
        Z += 8


def make_pool(rng, T, hh, P, S, used, tused):
    """One unscaled pool: wheel block at random positions, record region below it."""
    w = T - hh
    D = draw_labels(rng, S, used)
    used |= diffs(D)
    S = D[-1]
    slot = 2 * S + 1
    step = S + 1
    pos = sorted(rng.sample(range(P), w))
    W = slot * max(pos) + S
    qh = next_prime(hh + 1)
    B = [2 * qh * j + j * j % qh for j in range(hh + 1)]
    bw = S + 2 * step * max(B)
    Rr = 2 * bw + 1
    WE = [tuple(sorted(e)) for e in WHEEL_EDGES]
    lengths = [D[y] - D[x] for x, y in WE]
    A_REGION = draw_region(rng, Rr, step * max(B), lengths, tused)
    rho = Rr * max(A_REGION) + bw
    omega = max(W, rho) + rho + 1
    marks, helpers, rows, kind = [], [], [], {}
    for e, d in enumerate(lengths):
        u = Rr * A_REGION[e] + step * max(B)
        marks.append((u, u + d))
        kind[u] = kind[u + d] = ("record", e)
        for j in range(1, hh + 1):
            pr = (u - step * B[j], u + d + step * B[j])
            helpers.append(pr)
            kind[pr[0]] = kind[pr[1]] = ("helper", e)
    for p in pos:
        r = tuple(omega + slot * p + D[x] for x in range(6))
        rows.append(r)
        for v in r:
            kind[v] = ("wheel", p)
    assert len(kind) == 2 * (len(marks) + len(helpers)) + 6 * len(rows)
    return dict(D=D, S=S, pos=pos, marks=marks, helpers=helpers, rows=rows, kind=kind,
                width=max(kind), w=w)


def make_host(level, table, k, hh, P, seed):
    T = thresholds(level, table)[3]
    S = 31
    rng = Random(f"density4:{level}:{table}:{k}:{hh}:{P}:{seed}")
    used, tused = set(), set()
    pools = [make_pool(rng, T, hh, P, S, used, tused) for _ in range(k)]
    R = 2 * max(pl["width"] for pl in pools) + 1
    q = next_prime(k)
    idx = [2 * q * i + i * i % q for i in range(k)]
    assert is_sidon(idx)          # sums of two indices (doubles included) are distinct
    H = dict(T=T, hh=hh, w=T - hh, P=P, S=max(pl["S"] for pl in pools), R=R, idx=idx, k=k, marks=[], helpers=[], rows=[],
             kind={}, blocks=[])
    for b, (pl, a) in enumerate(zip(pools, idx)):
        sh = 1 + R * a
        blk = []
        for x, kd in pl["kind"].items():
            H["kind"][sh + x] = (kd[0], b) + kd[1:]
            blk.append(sh + x)
        H["blocks"].append(sorted(blk))
        H["marks"] += [(sh + u, sh + v) for u, v in pl["marks"]]
        H["helpers"] += [(sh + u, sh + v) for u, v in pl["helpers"]]
        H["rows"] += [tuple(sh + v for v in r) for r in pl["rows"]]
    H["host"] = set(H["kind"])
    H["target"] = {v for pr in H["marks"] for v in pr}
    H["labels"] = [pl["D"] for pl in pools]
    assert is_sidon(H["target"])
    return H


def block_quads(H):
    """All additive four-sets: inside a block, or 2+2 across two blocks with equal differences
    (DENSITY3 Lemma 1: R > 2*width and Sidon-with-doubles indices)."""
    out = []
    bydiff = []
    for blk in H["blocks"]:
        out += additive_quads(blk)
        dd = defaultdict(list)
        for a, b in combinations(blk, 2):
            dd[b - a].append((a, b))
        bydiff.append(dd)
    for i, j in combinations(range(len(bydiff)), 2):
        di, dj = bydiff[i], bydiff[j]
        if len(di) > len(dj):
            di, dj = dj, di
        for d, prs in di.items():
            other = dj.get(d)
            if other:
                for a, b in prs:
                    for c, e in other:
                        out.append(tuple(sorted((a, b, c, e))))
    return out


class BlockRefiner(Refiner):
    def __init__(self, H, L, table, check_quads=False):
        self.C, self.I, self.L = sorted(H["host"]), set(H["target"]), L
        self.th = thresholds(L, table)
        self.quads = block_quads(H)
        if check_quads:
            assert sorted(self.quads) == sorted(additive_quads(self.C))
        by_pair, by_vert = defaultdict(list), defaultdict(list)
        for i, (a, b, c, d) in enumerate(self.quads):
            for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
                by_pair[p].append(i)
            for v in (a, b, c, d):
                by_vert[v].append(i)
        self.by_pair, self.by_vert = by_pair, by_vert


def initial_loads(ref, H):
    """Exact initial pair loads from the four-set index; marks must be exactly T, all else < T."""
    T = H["T"]
    marks = {tuple(pr) for pr in H["marks"]}
    bad, mx = [], Counter()
    for p, js in ref.by_pair.items():
        ld = len(js)
        if p in marks:
            if ld != T: bad.append((p, ld))
            continue
        ka, kb = H["kind"][p[0]], H["kind"][p[1]]
        if ka[1] != kb[1]:
            cls = "cross-pool"
        elif ka[0] == kb[0] == "wheel":
            cls = "wheel same position" if ka[2] == kb[2] else "wheel two positions"
        elif "wheel" in (ka[0], kb[0]):
            cls = "wheel-region"
        else:
            cls = "region"
        mx[cls] = max(mx[cls], ld)
        if ld >= T: bad.append((p, ld))
    for pr in marks:                      # a mark with no four-set at all would be missing above
        if pr not in ref.by_pair: bad.append((pr, 0))
    return bad, mx


def ok_host(level, table, k, hh, P, seed):
    """Build and test the initial pair-load conditions; returns (H, ref, mx) or None."""
    if P < hh or P < thresholds(level, table)[3] - hh:
        return None
    H = make_host(level, table, k, hh, P, seed)
    ref = BlockRefiner(H, level, table)
    bad, mx = initial_loads(ref, H)
    return None if bad else (H, ref, mx)


def ties_ratio(level, table, k):
    """DENSITY2_TIES's helper layout at the same L and k: t and the largest site."""
    T, V = thresholds(level, table)[3:]
    g = {"ordinary": 2, "final": 4}[table] if level <= 8 else max(2, level // 23)
    Hd = density2_ties.make_helper_host(level, table, g, k)
    t = len(Hd["rows"])
    Md = max(Hd["host"])
    return t, Md, t / (Md * V) ** (1 / 3)


QUAD_CHECK_MAX = 1400
HH_GRID = (3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32)
P_FIRST, P_LAST = 4, 12          # P = T * 2^i for P_FIRST <= i < P_LAST


def search(level, table, k, seed):
    """The first (hh, P) in the order hh ascending, then P = 16T, 32T, ... ascending, whose layout
    passes the initial pair-load test and the lex replay (marks only, certified wheels, end vertex
    loads below V). Every failed candidate is printed."""
    T = thresholds(level, table)[3]
    for hh in HH_GRID:
        if hh >= T // 2:
            break
        for i in range(P_FIRST, P_LAST):
            P = T << i
            H = make_host(level, table, k, hh, P, seed)
            ref = BlockRefiner(H, level, table)
            bad, mx = initial_loads(ref, H)
            if bad:
                print(f"  try hh={hh} P={P}: {len(bad)} pairs with wrong initial load", flush=True)
                continue
            res = ref.run("lex")
            ef, maxv, V = end_stats(res, level, table)
            if maxv < V and lex_ok(H, res):
                return H, ref, mx, hh
            print(f"  try hh={hh} P={P}: lex replay fails (max end vertex load {maxv}, V={V})", flush=True)
    raise RuntimeError("no layout found")


def lex_ok(H, res):
    return ({r[1] for r in res["trace"]} == set(H["marks"]) and all(r[0] == 4 for r in res["trace"])
            and wheel_cert_ok(H["rows"], res["adj"]))


def replay(level, table, k, seed=1, n_seeds=5):
    t0 = time.time()
    T, V = thresholds(level, table)[3:]
    m = level ** 8
    print(f"random L={level} table={table} k={k} layout_seed={seed}: search", flush=True)
    H, ref, mx, hh = search(level, table, k, seed)
    M = max(H["host"])
    t = len(H["rows"])
    if len(H["host"]) <= QUAD_CHECK_MAX:      # the block four-set index is complete (DENSITY3 Lemma 1)
        assert sorted(ref.quads) == sorted(additive_quads(ref.C))
    marks = H["marks"]
    comps = {frozenset(x) for x in H["rows"]} | {frozenset(pr) for pr in H["helpers"]}
    helper_of = {}
    for mk in marks:
        for pr in H["helpers"]:
            if pr[0] + pr[1] == mk[0] + mk[1]:
                helper_of[frozenset(pr)] = mk
    length_of = {}
    for b in range(k):
        for mk in marks:
            if H["kind"][mk[0]][1] == b:
                length_of[(b, mk[1] - mk[0])] = mk
    print(f"  chosen: T={T} V={V} helpers/record={hh} "
          f"w={T - hh} P={H['P']} S={H['S']} R={H['R']} max_site_M={M} |U|={len(H['host'])} "
          f"initial_quads={len(ref.quads)}", flush=True)
    print(f"  labels={H['labels']}", flush=True)
    print("  max initial loads: " + " ".join(f"{c.replace(' ', '_')}={v}" for c, v in sorted(mx.items()))
          + f" (<T={T}; marks =T)", flush=True)
    base = None
    for od in orders(n_seeds):
        res = ref.run(od)
        assert res["initial_el4"] == {tuple(pr) for pr in marks}
        assert all(r[0] == 4 for r in res["trace"]) and len(res["trace"]) == len(marks)
        assert {r[1] for r in res["trace"]} == set(marks)
        assert sorted(res["F"]) == sorted(H["target"])
        assert {frozenset(x) for x in census.components(res["U"], res["adj"])} == comps
        for e in res["E"]:
            a, b = sorted(e)
            tag = res["origin"][e]
            assert tag[0] == "4yes"
            if e in helper_of:
                assert tag[1] == helper_of[e]
            else:
                assert tag[1] == length_of[(H["kind"][a][1], b - a)]
        assert wheel_cert_ok(H["rows"], res["adj"])
        ef, maxv, V = end_stats(res, level, table)
        assert maxv < V and ef <= 24 * m * level ** 3
        key = (frozenset(res["E"]), frozenset(res["U"]), t, ef, maxv)
        base = base or key
        assert key == base
        print(f"  order={od}: queries={len(res['trace'])} |E|={len(res['E'])} t={t} edge_free={ef} "
              f"max_end_vertex_load={maxv}<V={V} same_as_lex=True", flush=True)
    ratio = t / (M * V) ** (1 / 3)
    td, Md, rd = ties_ratio(level, table, k)
    print(f"  RESULT L={level} table={table} k={k}: t={t} M={M} t/(MV)^(1/3)={ratio:.4f} | "
          f"DENSITY2_TIES same L,k: t={td} M={Md} ratio={rd:.4f}", flush=True)
    print(f"time {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    return ratio


ROWS = [  # (level, table, pools k)
    (6, "ordinary", 1), (6, "ordinary", 2), (6, "ordinary", 4), (6, "ordinary", 8),
    (8, "ordinary", 1), (8, "ordinary", 2), (8, "ordinary", 4),
    (10, "ordinary", 1), (10, "ordinary", 2), (10, "ordinary", 4),
]   # the final table is not replayed: see DENSITY4_RANDOM.md [open]

if __name__ == "__main__":
    a = sys.argv[1:]
    if a:
        replay(int(a[0]), a[1], int(a[2]), int(a[3]) if len(a) > 3 else 1)
    else:
        for level, table, k in ROWS:
            replay(level, table, k)
