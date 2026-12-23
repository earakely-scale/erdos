"""MOBTERM_LK at k=11 on EP2's 2,473-site core. Run python3 -B mobterm_lk2.py.

Imports mobterm and mobterm_lk unchanged; only the k=11 driver, the reference
row and the per-level failure table are new.
"""
import resource
import sys
import time
from collections import Counter

import mobterm
import mobterm_lk

K = 11
# (L, |X|, pad pairs, pair bound R, T4, vertex bound, T5)
REFERENCE = (13, 2473, 8233, 2281, 2704, 1879544, 2249728)


def level_table(sites, D, sums, diffs, upto):
    """The three sufficient tests (1) of MOBTERM_LK at each level 7..upto."""
    n = len(sites)
    W = max(map(abs, sites))
    B = 4 * (W + D) + 1
    R = max(sums.values()) + max(diffs.values())
    counts = (sums[0], sums[5], diffs[1], diffs[D])
    rows = []
    for L in range(7, upto + 1):
        _, _, _, T4, T5 = mobterm.thresholds(L, "final")
        m = sum(max(0, T4 - c) for c in counts)
        top = max(mobterm.sidon_et(m), default=0)
        H = max(W, 343 + D, 2 * B * top + D)
        rows.append((L, T4, T5, R < T4, (n - 1) * R < 3 * T5, 4 * H < L ** 16 // 12))
    return R, rows


def exact_vertex_loads(sites, sums):
    """All four-sets on X through each site (not only edge-free ones).

    A four-set {a,b,c,d} with a+b=c+d has exactly one such splitting, so the
    four-sets through a are sum over x != a of (r(a+x) - 1).
    """
    xs = sorted(sites)
    return max(sum(sums[a + x] - 1 for x in xs if x != a) for a in xs)


def exact_pair_load(sites, sums, diffs):
    """Max over pairs {a<b} of X of the four-sets on X containing both a and b.

    Same side: r(a+b)-1 partner pairs. Opposite sides: a+c=b+d, i.e. pairs
    {c,d} with d-c=b-a, minus the pair itself and pairs sharing a or b
    (only (b, 2b-a) and (2a-b, a) can).
    """
    xs = set(sites)
    best = 0
    for a in sites:
        for b in sites:
            if a < b:
                g = b - a
                opp = diffs[g] - 1 - (2 * b - a in xs) - (2 * a - b in xs)
                best = max(best, sums[a + b] - 1 + opp)
    return best


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    mobterm_lk.check_record_exceptions()
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = 9 * (K + 10) + 2
    Wk = (3 + 9 * (K + 12)) * D
    assert len(sites) == 2473 and sums_used == [0, 5] and lengths == [1, D]
    assert all(3 * D <= abs(x) < Wk for x in sites)
    sums, diffs = mobterm_lk.site_counts(sites)

    R, rows = level_table(sites, D, sums, diffs, 16)
    print(f"k={K} D={D} |X|={len(sites)} sum/diff maxima="
          f"{max(sums.values())}/{max(diffs.values())} R={R} (n-1)R/3={(len(sites) - 1) * R // 3}")
    print("level tests (1): L T4 T5 R<T4 (n-1)R<3T5 4H<A")
    for row in rows:
        print("  " + " ".join(str(v) for v in row))
    first = next(r[0] for r in rows if all(r[3:]))

    L, B, indices, load = mobterm_lk.choose_level(sites, D, sums, diffs)
    assert L == first and load == R
    mobterm_lk.check_band(indices)
    C, I, rec, pads, cls, shift, dummy = mobterm_lk.separated_host(sites, D, L, B, indices)
    T1, _, _, T4, T5 = mobterm.thresholds(L, "final")
    vertex_bound = (len(sites) - 1) * load // 3
    assert load < T4 and vertex_bound < T5
    assert (L, len(sites), len(indices), load, T4, vertex_bound, T5) == REFERENCE
    pad_counts = {key: len(pads[key]) for key in rec}
    core_counts = {key: len(cls[key]) for key in rec}
    print(f"chosen L={L} B={B} pad pairs={len(indices)} per class {pad_counts}, "
          f"X edges per class {core_counts}, |C|={len(C)}, shift={shift}")

    expected = {frozenset(pair): key for key in rec for pair in cls[key] + pads[key]}
    assert len(expected) == sum(len(cls[key]) + len(pads[key]) for key in rec)
    assert all(mobterm.relation(*edge, 5, D) == [key] for edge, key in expected.items())
    degrees = Counter(v for edge in expected for v in edge)
    assert max(degrees.values()) == 4 < T1 and degrees[dummy] == 0
    print(f"pair bound={load} < T4={T4}, vertex bound={vertex_bound} < T5={T5}", flush=True)
    mobterm_lk.check_pad_quads(sorted(set(C) - set(I)), sums, cls, pads)
    mobterm_lk.check_queries(C, I, rec, expected, T4)
    mobterm_lk.check_terminal_estimates(L, len(C) - len(I), max(sums.values()),
                                        max(diffs.values()))
    print(f"  query certificate: four Yes queries, zero deletions, {len(expected)} edges "
          f"({len(expected) - len(indices)} on X), isolated dummy", flush=True)

    # Components: X's edge set is the induced four-relation graph on X; every pad
    # pair is a single edge; the dummy is isolated.
    on_x = {e for e in expected if e <= set(sites)}
    assert len(on_x) == len(expected) - len(indices)
    pad_vertices = [v for e in expected if not e <= set(sites) for v in e]
    assert len(pad_vertices) == len(set(pad_vertices)) == 2 * len(indices)
    assert set(pad_vertices).isdisjoint(sites)
    assert set(C) - set(I) == set(sites) | set(pad_vertices) | {dummy}

    # Remark only: the smallest failing level, measured with exact loads.
    _, _, _, T4_12, T5_12 = mobterm.thresholds(L - 1, "final")
    exact = exact_vertex_loads(sites, sums)
    exact_pair = exact_pair_load(sites, sums, diffs)
    assert exact_pair <= R and exact <= vertex_bound
    print(f"remark L={L - 1}: R={R} < T4={T4_12}; (n-1)R/3={vertex_bound} >= T5={T5_12}; "
          f"exact max four-sets on X through one site={exact}, "
          f"through one pair={exact_pair}", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
