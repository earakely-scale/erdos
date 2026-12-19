"""DENSITY4_RANDOM's within-pool wheel load (Erdős #530, BOUND part P6e).

Imports density4_random's builders unchanged and classifies the initial-load failures of every
rejected candidate (and of the accepted one) by pair class and kind:

* kinds: `load>=T` (a non-mark pair with load >= T), `mark!=T` (a mark with load != T),
  `uncovered` (a mark in no four-set);
* classes: as in density4_random.initial_loads (region, wheel same position, wheel two positions,
  wheel-region, cross-pool); marks are class `mark`.

Part 1 (`part1`): for k = 1, 2 at L = 6, 8, 10, h = 3, layout seed 1, every P on density4_random's
grid T*2^i up to the accepted P. It asserts that the bad-pair total equals len(bad) of
density4_random.initial_loads, and that the accepted P is density4_random.search's P.

The wheel-same-position identity [exact computation, asserted on every candidate]: for a pair
{(p,x),(p,y)} of one wheel row, k = 1,
    load = (w - 1) + 2*a(p) + [D_y - D_x is a record length],
where a(p) = #{d > 0 : p - d, p + d in pos} is the number of 3-APs of wheel positions centred at p.
For k >= 2 the load exceeds this by exactly the number of pairs of the other blocks at difference
D_y - D_x (DENSITY3 Lemma 1; asserted), logged as the `extra` histogram.

Part 2 (`part2`): k = 1, seeds 1..5, the sqrt(2) grid of density4_seeds.grid: the least P (P*) at
which the wheel-same-position class has no bad pair, and the least P at which no class has one;
with the exact first-moment bound E[#centres with a(p) >= 2] for a uniform w-subset of range(P).

  python3 density4_wheel_load.py > density4_wheel_load.log
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path
import sys
import time
from random import Random
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_random as d4
from density4_random import make_host, BlockRefiner, initial_loads, P_FIRST, P_LAST
from density4_seeds import grid
from reach_fastrefine import thresholds

CLASSES = ["mark", "region", "wheel_same_position", "wheel_two_positions", "wheel-region", "cross-pool"]


def pair_class(H, p):
    ka, kb = H["kind"][p[0]], H["kind"][p[1]]
    if ka[1] != kb[1]:
        return "cross-pool"
    if ka[0] == kb[0] == "wheel":
        return "wheel_same_position" if ka[2] == kb[2] else "wheel_two_positions"
    if "wheel" in (ka[0], kb[0]):
        return "wheel-region"
    return "region"


def centres(pos):
    s = set(pos)
    return {p: sum(1 for d in range(1, p + 1) if p - d in s and p + d in s) for p in pos}


def analyse(level, table, k, hh, P, seed):
    """Bad pairs by (kind, class), max load per class, and the wheel-identity check."""
    T = thresholds(level, table)[3]
    H = make_host(level, table, k, hh, P, seed)
    ref = BlockRefiner(H, level, table)
    bad_ref, _ = initial_loads(ref, H)
    marks = {tuple(pr) for pr in H["marks"]}
    badc, mx = Counter(), Counter()
    bad_centres = defaultdict(set)          # (pool, position) of bad wheel-same-position pairs
    w = H["w"]
    # per pool: 3-AP centre counts and the record lengths
    pool_pos = defaultdict(list)
    for v, kd in H["kind"].items():
        if kd[0] == "wheel":
            pool_pos[kd[1]].append(kd[2])
    a = {b: centres(sorted(set(ps))) for b, ps in pool_pos.items()}
    lens = defaultdict(set)
    for u, v in H["marks"]:
        lens[H["kind"][u][1]].add(v - u)
    extra = Counter()                        # load minus the k=1 identity, wheel same position
    bdiff = []                               # per block: Counter of pair differences
    for blk in H["blocks"]:
        c = Counter()
        for i, x in enumerate(blk):
            for y in blk[i + 1:]:
                c[y - x] += 1
        bdiff.append(c)
    for p, js in ref.by_pair.items():
        ld = len(js)
        if p in marks:
            cls = "mark"
            mx[cls] = max(mx[cls], ld)
            if ld != T:
                badc[("mark!=T", cls)] += 1
            continue
        cls = pair_class(H, p)
        mx[cls] = max(mx[cls], ld)
        if cls == "wheel_same_position":
            ka = H["kind"][p[0]]
            b, pp = ka[1], ka[2]
            pred = (w - 1) + 2 * a[b][pp] + ((p[1] - p[0]) in lens[b])
            ex = ld - pred
            # DENSITY3 Lemma 1: the other four-sets are 2+2 across blocks with equal differences
            cross = sum(c[p[1] - p[0]] for bb, c in enumerate(bdiff) if bb != b)
            assert ex == cross, (p, ld, pred, cross)
            extra[ex] += 1
        if ld >= T:
            badc[("load>=T", cls)] += 1
            if cls == "wheel_same_position":
                bad_centres[H["kind"][p[0]][1]].add(H["kind"][p[0]][2])
    for pr in marks:
        if pr not in ref.by_pair:
            badc[("uncovered", "mark")] += 1
    assert sum(badc.values()) == len(bad_ref)
    # with k = 1 the bad wheel rows are exactly the centres of >= 2 three-term APs (h = 3)
    ac = {b: sorted(pp for pp, c in a[b].items() if 2 * c >= hh + 1) for b in a}
    if k == 1:
        assert {b: sorted(s) for b, s in bad_centres.items()} == {b: v for b, v in ac.items() if v}
    return dict(H=H, bad=badc, mx=mx, extra=extra, nbad=len(bad_ref), a=a, ac=ac)


def fmt_bad(badc):
    if not badc:
        return "none"
    return " ".join(f"{kd}:{c}={n}" for (kd, c), n in sorted(badc.items()))


def first_moment(w, P):
    """Exact E[#p in pos with a(p) >= 2] <= sum_p sum_{d1<d2} Pr(p, p+-d1, p+-d2 in pos)
    = #{(p,d1<d2)} * (w)_5/(P)_5 for a uniform w-subset pos of range(P)."""
    n = sum(comb(min(p, P - 1 - p), 2) for p in range(P))
    num, den = 1, 1
    for i in range(5):
        num *= (w - i)
        den *= (P - i)
    return Fraction(n * num, den)


def part1():
    print("PART 1: bad pairs by kind:class, seed 1, h=3, density4_random grid T*2^i", flush=True)
    for level in (6, 8, 10):
        for k in (1, 2):
            t0 = time.time()
            T = thresholds(level, "ordinary")[3]
            print(f"L={level} k={k} T={T} w={T - 3}", flush=True)
            for i in range(P_FIRST, P_LAST):
                P = T << i
                r = analyse(level, "ordinary", k, 3, P, 1)
                mxs = " ".join(f"{c}={r['mx'][c]}" for c in CLASSES if c in r["mx"])
                ex = " ".join(f"{e}:{n}" for e, n in sorted(r["extra"].items()))
                nac = sum(len(v) for v in r["ac"].values())
                print(f"  P={P} P/T={P // T}: bad={r['nbad']} [{fmt_bad(r['bad'])}] max: {mxs} | "
                      f"centres_with_2a>=4: {nac} | wheel_same extra-load histogram {{{ex}}}", flush=True)
                if r["nbad"] == 0:
                    print(f"  accepted-by-loads P={P}", flush=True)
                    break
            print(f"time L={level} k={k} {time.time() - t0:.0f}s", file=sys.stderr, flush=True)


def part2():
    print("PART 2: k=1, h=3, seeds 1..5, sqrt(2) grid (density4_seeds.grid)", flush=True)
    for level in (6, 8, 10):
        T = thresholds(level, "ordinary")[3]
        w = T - 3
        stars, alls = [], []
        for seed in range(1, 6):
            t0 = time.time()
            pstar = pall = None
            trail = []
            for P in grid(T):
                r = analyse(level, "ordinary", 1, 3, P, seed)
                ws = sum(n for (kd, c), n in r["bad"].items() if c == "wheel_same_position")
                trail.append(f"{P}:{r['nbad']}/{ws}")
                if ws == 0 and pstar is None:
                    pstar = P
                if r["nbad"] == 0:
                    pall = P
                    break
            assert pstar is not None and pall is not None
            stars.append(pstar)
            alls.append(pall)
            print(f"  L={level} seed={seed}: P*={pstar} P*/T={pstar / T:.1f} P_all={pall} "
                  f"(trail P:bad/wheel_same {' '.join(trail)})", flush=True)
            print(f"time L={level} seed={seed} {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
        # first-moment bound: least grid P with E <= 1/2
        pb = next((P for P in grid(T) if first_moment(w, P) <= Fraction(1, 2)), None)
        em = " ".join(f"{P}:{float(first_moment(w, P)):.3g}" for P in grid(T))
        print(f"  L={level} T={T} w={w}: P* over seeds {stars}, P_all {alls}; "
              f"w^(5/2)/4={w ** 2.5 / 4:.0f}; first-moment E(P) on grid {em}; "
              f"least grid P with E<=1/2: {pb}", flush=True)


def part3(n=2000):
    """Monte Carlo [heuristic check of the first-moment bound]: the number of wheel rows with
    a(p) >= 2 for n uniform w-subsets of range(P) (random.Random(7)), at the measured P*."""
    print(f"PART 3: #centres with a(p)>=2 in {n} uniform w-subsets of range(P), Random(7)", flush=True)
    for w, P in [(33, 1629), (33, 2304), (61, 5792), (61, 8192), (97, 9050), (97, 12800), (97, 25600)]:
        rng = Random(7)
        cs = []
        for _ in range(n):
            a = centres(sorted(rng.sample(range(P), w)))
            cs.append(sum(1 for v in a.values() if v >= 2))
        print(f"  w={w} P={P}: mean={sum(cs) / n:.3f} Pr(0)={cs.count(0) / n:.3f} "
              f"first-moment bound E={float(first_moment(w, P)):.3f}", flush=True)


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a or a[0] == "part1":
        part1()
    if not a or a[0] == "part2":
        part2()
    if not a or a[0] == "part3":
        part3()
