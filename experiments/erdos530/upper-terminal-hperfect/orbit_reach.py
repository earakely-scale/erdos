"""Exact checks for ORBIT_REACH.md (Erdős #530 BOUND P8g, t-cbc46c50e6).

Part A: integer arithmetic for the width-W estimate (R1)-(R3) on BOUND §5's prime
rows and on ORBIT_WINDOW's asymptotic rows L = 6, 7, 8.
Part B: the L = 6 ORBIT_WINDOW host under the preceding ordinary refinement.
"""

from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "upper-marginal-sharp" / "terminal"))

import density  # noqa: E402
from density2 import next_prime  # noqa: E402
from reach_fastrefine import additive_quads, refine, thresholds  # noqa: E402
from sidon import is_sidon  # noqa: E402
from orbit_window import et_site  # noqa: E402


def iroot4_ceil(m):
    l = 1
    while l**4 < m:
        l += 1
    return l


def g(u, W, l):
    """(R1) divided by u: positive iff u live sites cannot fit in width W."""
    return u * (u - 1) ** 2 - (2 * W - 1) * (2 * (u - 1) + 2 * l**3 + 8 * l**2 + 12 * u * l)


def u_max(W, l):
    """Largest u >= 1 with g(u) <= 0; g is convex on u >= 1 and g(1) < 0."""
    assert g(1, W, l) < 0
    lo, hi = 1, 2
    while g(hi, W, l) <= 0:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if g(mid, W, l) <= 0:
            lo = mid
        else:
            hi = mid
    return lo


def r2_holds(u, W, l):
    """(R2) exactly, in integers: u^3 <= 64 W l^3 or u^2 <= 225 W l."""
    return u**3 <= 64 * W * l**3 or u * u <= 225 * W * l


def least_width(m, l):
    """Least W with u_max(W) >= m (u_max is monotone in W)."""
    lo, hi = 1, 1
    while u_max(hi, l) < m:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if u_max(mid, l) >= m:
            hi = mid
        else:
            lo = mid
    return hi


def part_a(name, m, M):
    l = iroot4_ceil(m)
    assert l >= 4 and (l - 1) ** 4 < m <= l**4
    rows = []
    for label, W in (("m", m), ("floor(m^1.5)", isqrt(m**3)), ("M/64", M // 64),
                     ("3M/4+31", 3 * (M // 4) + 31), ("M", M)):
        u = u_max(W, l)
        assert r2_holds(u, W, l), (name, label)
        assert g(u + 1, W, l) > 0
        rows.append(f"{label}:{u}")
    Ws = least_width(m, l)
    # (R3): m^2/(225 l) < W_* <= m^2/l  (the second by u = m satisfying (R1) at W = m^2/l)
    assert 225 * l * Ws > m * m
    assert g(m, m * m // l + 1, l) <= 0 and Ws <= m * m // l + 1
    B = 3 * (M // 4) + 31
    vacuous = u_max(B, l) >= 4 * m
    assert vacuous
    print(f"{name}: m={m} l={l} u_max[{' '.join(rows)}] W*={Ws} "
          f"m^2/(225l)={m * m // (225 * l)} m^2/l={m * m // l} "
          f"B_orbit={B} B/W*={B // Ws} u_max(B)>=4m:{vacuous}", flush=True)


def orbit_host(level):
    """ORBIT_WINDOW's padded host (same construction as orbit_window.padded_replay)."""
    m = level**8
    band = m * m // 4
    cutoff = thresholds(level, "ordinary")[3]
    offsets = (0, 1, 3, 7, 15, 31)
    pairs = sorted(tuple(sorted(edge)) for edge in density.WHEEL_EDGES)
    q = next_prime(10 * cutoff + 1)
    starts = [1 + 63 * et_site(q, i) for i in range(10 * cutoff + 1)]
    width = starts[-1] + 31

    def row(start, pair):
        i, j = pair
        return (start, start + offsets[j] - offsets[i] + (3 * band if j == 5 else 0))

    marked = [row(start, pair) for start, pair in zip(starts[:10], pairs)]
    core = tuple(starts[10] + off + (3 * band if i == 5 else 0) for i, off in enumerate(offsets))
    helpers = [row(s, pair) for s, pair in zip(starts[11:], [p for p in pairs for _ in range(cutoff - 1)])]
    assert len(helpers) == 10 * (cutoff - 1)
    p = next_prime((m + 31) // 32)
    stride = 1 + width // p
    lower = sorted(band + 3 * et_site(p, i) for i in range(0, p, stride))
    padding = set(lower) | {x + 1 for x in lower}
    marks = {v for pr in marked for v in pr}
    target = set(lower) | marks
    host = padding | marks | set(core) | {v for pr in helpers for v in pr}
    assert is_sidon(target) and 1 <= min(host) and max(host) <= m * m
    return m, host, target, lower, padding, marked, cutoff


def part_b(level):
    m, host, target, lower, padding, marked, cutoff = orbit_host(level)
    P = len(lower)
    # Middle band alone: every additive four-set is a rectangle of two unit pairs.
    band_quads = additive_quads(padding)
    assert len(band_quads) == comb(P, 2)
    for a, b, c, d in band_quads:
        assert b == a + 1 and d == c + 1
    # (R1)'s Cauchy-Schwarz step on the band: B^2 <= (2W-1)(B + 2Q).
    u = len(padding)
    W = max(padding) - min(padding)
    Bp = comb(u, 2)
    assert Bp * Bp <= (2 * W - 1) * (Bp + 2 * len(band_quads))
    # With the unit matching as graph, no band four-set is edge-free: the whole Q is the edge term.
    unit = {frozenset((x, x + 1)) for x in lower}
    assert all(frozenset((a, b)) in unit for a, b, c, d in band_quads)
    l = iroot4_ceil(m)
    print(f"band L={level}: P={P} four-sets={len(band_quads)}=C(P,2) span={W} "
          f"edge_free_with_unit_matching=0 l={l}", flush=True)

    # True preceding level l: loads stay below l^2 and l^3, so the run stops at once.
    t0 = time.time()
    live, adj, rec, edges, origin, steps, nq = refine(host, target, l)
    assert rec == [] and live == host and not edges and steps == 1
    print(f"preceding ordinary refinement at l={l}: queries=0 output=host "
          f"(|host|={len(host)}, four-sets={nq}) [{time.time() - t0:.1f}s]", file=sys.stderr)
    print(f"preceding l={l}: terminal at once, record=0 edges=0 output=host |host|={len(host)} four-sets={nq}",
          flush=True)

    # Mechanism control at a level l' with T + 1 < l'^2 <= T + 1 + P: only unit pairs are heavy.
    lp = isqrt(cutoff + 1 + P)
    assert (cutoff + 1) < lp * lp <= cutoff + 1 + P and lp < l
    live, adj, rec, edges, origin, steps, nq = refine(host, target, lp)
    unit_mark = next(pr for pr in marked if pr[1] - pr[0] == 1)
    assert rec == list(unit_mark), rec
    assert live == host - set(unit_mark)
    assert all(max(e) - min(e) == 1 for e in edges)
    assert {frozenset((x, x + 1)) for x in lower} <= edges
    assert max(len(adj[v]) for v in live) == 1
    print(f"control l'={lp}: one rule-4 Yes on unit mark {unit_mark}; record=2 sites, "
          f"edges={len(edges)} all of gap 1, including all {P} middle pairs; live=host minus the 2 recorded sites, live+record=host", flush=True)


def main():
    t0 = time.time()
    print("Part A: (R1)-(R3) integer checks")
    for p in (50021, 250007):
        part_a(f"BOUND prime row p={p}", 8 * p, 64 * p * p)
    for level in (6, 7, 8):
        part_a(f"ORBIT_WINDOW L={level}", level**8, level**16)
    print("Part B: ORBIT_WINDOW L=6 host under the preceding refinement")
    part_b(6)
    print("all assertions passed")
    print(f"[{time.time() - t0:.1f}s]", file=sys.stderr)


if __name__ == "__main__":
    main()
