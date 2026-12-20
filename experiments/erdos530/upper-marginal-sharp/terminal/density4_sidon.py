"""DENSITY4_RANDOM with Sidon wheel positions (Erdős #530, BOUND part P6m).

DENSITY4_WHEEL (P6e) shows that with uniform random wheel positions the class "wheel same
position" forces P* ~ w^{5/2}, and proves that a Sidon position set has a(p) <= 1, so that class
never rejects. This script runs the same hosts with Sidon positions.

Nothing in density4_random / density4_wheel_load is edited. `make_pool_sidon` below is
density4_random.make_pool with one change: after the original draw `rng.sample(range(P), w)`
(kept, and discarded, so that the labels D_j and the record region are exactly those of the
random-position host with the same (L, k, h, P, seed)), `pos` is replaced by a Sidon w-subset of
range(P) from `sidon_positions`. The module attributes density4_random.make_pool / make_host /
search and density4_wheel_load.make_host are rebound at run time (monkeypatch) so that P6a's
`replay` (all its per-order assertions) and P6e's `analyse` (classifier and identities) run
unchanged on the Sidon hosts.

Sidon construction (Bose 1942): p prime, n = p^2 - 1, theta a generator of GF(p^2)^*;
B = {a in [0, n) : theta^a - theta in GF(p)} has p elements and is Sidon modulo n. For a unit u
mod n and a shift r, (u*B + r) mod n is again Sidon mod n, and every subset of it that lies in
[0, P), P <= n, is a Sidon set of integers (x + y = z + v in Z forces equality mod n). For each P
we take primes p >= w in increasing order and, for each, multipliers u in a seeded random order
(at most U_TRIES of them); the first (p, u) for which some window [r, r + P) (cyclically) holds
>= w elements gives pos = a seeded random w-subset of that window, shifted to start inside [0, P).
is_sidon(pos), len(pos) == w and max(pos) < P are asserted for every pos used. If no (p, u) works,
the candidate P is reported as "no Sidon w-set from the construction" and skipped.

Parts (all h = 3, table ordinary):
  part1  P6a's search (density4_random.search with P6a's grid T*2^i) for L = 6, 8, 10, k = 1, 2,
         layout seed 1, then density4_random.replay's per-order assertions on the chosen layout;
         every rejected candidate is classified with density4_wheel_load.analyse.
  part2  sqrt(2) grid of density4_seeds.grid, k = 1, 2, seeds 1..5, L = 6, 8: P* (least P with no
         bad wheel-same-position pair) and P_all (least P with no bad pair), with the bad pairs by
         class of every rejected candidate.

  python3 -IB density4_sidon.py > density4_sidon.log      (part1 / part2 run one part)
Per-row times go to stderr, so the log is deterministic.
"""
from collections import Counter
from pathlib import Path
from random import Random
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import density4_random as d4
import density4_wheel_load as dwl
from density4_random import draw_labels, draw_region, diffs, BlockRefiner, lex_ok, end_stats, P_FIRST, P_LAST
from density4_seeds import grid
from density2 import WHEEL_EDGES, next_prime
from reach_fastrefine import thresholds
from sidon import is_sidon

U_TRIES = 400
P_EXTRA_PRIMES = 6


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def bose(p):
    """Bose's Sidon set mod p^2 - 1 (p an odd prime), via GF(p^2) = GF(p)[x]/(x^2 - c)."""
    c = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)   # a non-residue
    n = p * p - 1

    def mul(a, b):
        return ((a[0] * b[0] + c * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def pw(a, e):
        r = (1, 0)
        while e:
            if e & 1: r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r
    fac = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
    theta = next((a, b) for a in range(p) for b in range(1, p)
                 if all(pw((a, b), n // q) != (1, 0) for q in fac))
    B, z = [], (1, 0)
    for e in range(n):
        if z[1] == theta[1]:             # theta^e - theta has zero x-part
            B.append(e)
        z = mul(z, theta)
    assert len(B) == p
    sums = {(x + y) % n for i, x in enumerate(B) for y in B[i:]}
    assert len(sums) == p * (p + 1) // 2          # Sidon mod n, doubles included
    return B, n


_BOSE = {}


def sidon_positions(w, P, rng):
    """A Sidon w-subset of range(P) from a dilated, rotated Bose set; None if none is found."""
    p = next_prime(max(w, 3))                    # least prime >= w
    for _ in range(P_EXTRA_PRIMES):
        if p * p - 1 > 4 * P and p > w:          # larger p only makes windows sparser
            break
        if p not in _BOSE:
            _BOSE[p] = bose(p)
        B, n = _BOSE[p]
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        rng.shuffle(units)
        for u in units[:U_TRIES]:
            S = sorted(u * b % n for b in B)
            if P >= n:
                cand = S
            else:
                SS = S + [x + n for x in S]
                best = None
                j = 0
                for i in range(len(S)):
                    while j < len(SS) and SS[j] < SS[i] + P:
                        j += 1
                    if j - i >= w:
                        best = SS[i:j]
                        break
                if best is None:
                    continue
                cand = best
            pick = sorted(rng.sample(cand, w))
            lo = pick[0]
            pos = [x - lo for x in pick]
            assert max(pos) < P and len(pos) == w and is_sidon(pos)
            return pos
        p = next_prime(p + 1)
    return None


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


class NoSidon(Exception):
    pass


_ORIG_MAKE_POOL = d4.make_pool


def make_pool_sidon(rng, T, hh, P, S, used, tused):
    """density4_random.make_pool with pos a Sidon w-subset of range(P) (see module doc)."""
    w = T - hh
    D = draw_labels(rng, S, used)
    used |= diffs(D)
    S = D[-1]
    slot = 2 * S + 1
    step = S + 1
    rng.sample(range(P), w)                       # the random positions, drawn and discarded
    srng = Random(f"sidon:{P}:{D}:{sorted(used)}")   # own stream: rng's draws stay as in the original
    pos = sidon_positions(w, P, srng)
    if pos is None:
        raise NoSidon(P)
    assert is_sidon(pos) and len(pos) == w and max(pos) < P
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


_ORIG_MAKE_HOST = d4.make_host


def make_host_sidon(level, table, k, hh, P, seed):
    """density4_random.make_host, unchanged, with make_pool bound to make_pool_sidon."""
    d4.make_pool = make_pool_sidon
    try:
        H = _ORIG_MAKE_HOST(level, table, k, hh, P, seed)
    finally:
        d4.make_pool = _ORIG_MAKE_POOL
    for blk in range(k):
        ps = sorted({kd[2] for kd in H["kind"].values() if kd[0] == "wheel" and kd[1] == blk})
        assert len(ps) == H["w"] and is_sidon(ps) and max(ps) < P
    return H


def fmt_mx(mx):
    return " ".join(f"{c}={mx[c]}" for c in dwl.CLASSES if c in mx)


def wheel_same_bad(r):
    return sum(n for (kd, c), n in r["bad"].items() if c == "wheel_same_position")


def mark_detail(H, ref):
    """For every mark with load != T: its block, its length d, and the pairs of the other blocks
    at difference d, by class (each gives one 2+2 four-set across blocks, DENSITY3 Lemma 1)."""
    T = H["T"]
    out = []
    for u, v in sorted(H["marks"]):
        ld = len(ref.by_pair.get((u, v), ()))
        if ld == T:
            continue
        b, d = H["kind"][u][1], v - u
        cl = Counter()
        for bb, blk in enumerate(H["blocks"]):
            if bb == b:
                continue
            s = set(blk)
            for x in blk:
                if x + d in s:
                    ka, kb = H["kind"][x], H["kind"][x + d]
                    if ka[0] == kb[0] == "wheel":
                        c = "wheel_same" if ka[2] == kb[2] else f"wheel_two(dq={kb[2] - ka[2]})"
                    elif "wheel" in (ka[0], kb[0]):
                        c = "wheel-region"
                    else:
                        c = "region"
                    cl[c] += 1
        assert sum(cl.values()) == ld - T, (ld, T, cl)
        out.append(f"(block {b} d={d} load={ld}: " + " ".join(f"{c}:{n}" for c, n in sorted(cl.items())) + ")")
    return " ".join(out)


def search_sidon(level, table, k, seed):
    """density4_random.search's order (hh ascending, then P = T*2^i ascending) with Sidon
    positions; candidates with no Sidon w-set are skipped; rejected ones are classified."""
    T = thresholds(level, table)[3]
    for hh in d4.HH_GRID:
        if hh >= T // 2:
            break
        for i in range(P_FIRST, P_LAST):
            P = T << i
            try:
                H = make_host_sidon(level, table, k, hh, P, seed)
            except NoSidon:
                print(f"  try hh={hh} P={P} P/T={P // T}: no Sidon w-set from the construction", flush=True)
                continue
            ref = BlockRefiner(H, level, table)
            bad, mx = d4.initial_loads(ref, H)
            if bad:
                r = dwl.analyse(level, table, k, hh, P, seed)
                assert r["nbad"] == len(bad)
                assert k > 1 or wheel_same_bad(r) == 0   # [proved on paper] at k = 1: a(p) <= 1
                md = mark_detail(H, ref)
                print(f"  try hh={hh} P={P} P/T={P // T}: {len(bad)} pairs with wrong initial load "
                      f"[{dwl.fmt_bad(r['bad'])}] max: {fmt_mx(r['mx'])}"
                      + (f" | marks {md}" if md else ""), flush=True)
                continue
            res = ref.run("lex")
            ef, maxv, V = end_stats(res, level, table)
            if maxv < V and lex_ok(H, res):
                return H, ref, mx, hh
            print(f"  try hh={hh} P={P}: lex replay fails (max end vertex load {maxv}, V={V})", flush=True)
    raise RuntimeError("no layout found")


def install():
    d4.make_host = make_host_sidon
    d4.search = search_sidon
    dwl.make_host = make_host_sidon


PART1_ROWS = [(6, 1), (6, 2), (8, 1), (8, 2), (10, 1), (10, 2)]
# P6a's chosen P (density4_random.log, random positions, seed 1, h = 3)
P6A_P = {(6, 1): 4608, (6, 2): 4608, (8, 1): 8192, (8, 2): 65536, (10, 1): 12800, (10, 2): 51200}


def part1(rows=PART1_ROWS):
    print("PART 1: P6a search + replay with Sidon positions, layout seed 1, grid T*2^i", flush=True)
    for level, k in rows:
        t0 = time.time()
        T = thresholds(level, "ordinary")[3]
        w = T - 3
        print(f"sidon L={level} k={k} T={T} w={w} w^2={w * w}", flush=True)
        d4.replay(level, "ordinary", k, 1)
        # the chosen P is printed by replay ("chosen: ... P=..."); compare with P6a
        print(f"  P6a random-position P for L={level} k={k}: {P6A_P[(level, k)]} "
              f"(P/T={P6A_P[(level, k)] // T})", flush=True)
        print(f"time part1 L={level} k={k} {time.time() - t0:.0f}s", file=sys.stderr, flush=True)


# P6e's random-position P* at k = 1, seeds 1..5 (DENSITY4_WHEEL.md, density4_wheel_load.log)
P6E_PSTAR = {6: [1629, 814, 1629, 1629, 2304], 8: [5792, 5792, 5792, 11585, 5792],
             10: [12800, 12800, 36203, 12800, 12800]}


def part2(levels=(6, 8), ks=(1, 2), seeds=range(1, 6)):
    print("PART 2: sqrt(2) grid (density4_seeds.grid), h=3, Sidon positions", flush=True)
    for level in levels:
        T = thresholds(level, "ordinary")[3]
        w = T - 3
        for k in ks:
            stars, alls = [], []
            for seed in seeds:
                t0 = time.time()
                pstar = pall = None
                trail = []
                for P in grid(T):
                    try:
                        r = dwl.analyse(level, "ordinary", k, 3, P, seed)
                    except NoSidon:
                        trail.append(f"{P}:none")
                        continue
                    ws = wheel_same_bad(r)
                    assert max(c for a in r["a"].values() for c in a.values()) <= 1   # Sidon pos
                    assert k > 1 or ws == 0        # [proved on paper] at k = 1
                    if pstar is None and ws == 0:
                        pstar = P
                    trail.append(f"{P}:{r['nbad']}")
                    if r["nbad"]:
                        print(f"    L={level} k={k} seed={seed} P={P} P/T={P / T:.1f}: bad={r['nbad']} "
                              f"[{dwl.fmt_bad(r['bad'])}] max: {fmt_mx(r['mx'])}", flush=True)
                    else:
                        pall = P
                        break
                stars.append(pstar)
                alls.append(pall)
                print((f"  L={level} k={k} seed={seed}: P*={pstar} P*/T={pstar / T:.1f} P*/w^2={pstar / w ** 2:.2f} " if pstar
                       else f"  L={level} k={k} seed={seed}: P*=none on the grid ")
                      + (f"P_all={pall} P_all/T={pall / T:.1f} P_all/w^2={pall / w ** 2:.2f} " if pall
                         else "P_all=none on the grid ")
                      + f"(trail P:bad {' '.join(trail)})", flush=True)
                print(f"time part2 L={level} k={k} seed={seed} {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
            ref = f"; P6e random-position P* (k=1) {P6E_PSTAR[level]}" if k == 1 else ""
            print(f"  L={level} k={k} T={T} w={w}: Sidon P* {stars}, P_all {alls}{ref}", flush=True)


if __name__ == "__main__":
    install()
    a = sys.argv[1:]
    if not a or a[0] == "part1":
        part1()
    if not a or a[0] == "part2":
        part2()
    if a and a[0] == "row":                       # one part-1 row: row L k
        part1([(int(a[1]), int(a[2]))])
