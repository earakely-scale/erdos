"""MOBTERM_TAU9 §4. Check the short-gap reduction and construct the remaining
odd-face K4s directly. Run python3 -IB mobterm_tau9.py with NumPy and SciPy.
"""
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ep2
import mobterm_tau7 as M7
import mobterm_tau8 as M8


def close_pair(k, mid):
    """The two columns to delete, including when the gap crosses the seam."""
    return next(((a, b) for a in mid for b in mid if (b - a) % k in (1, 2)), None)


def check_merge(k, mid, pair):
    """With the outer rows removed, both sites can be sent to one small vertex."""
    rows = (0, k - 1)
    M8.check_build(k, rows, pair)
    kp, base, interior, _ = M8.build(k, rows, pair)
    assert kp == k - 2
    a, b = (k * (k // 2) + c for c in pair)
    assert set(interior[a]) & set(interior[b])
    assert len(M8.image([k * (k // 2) + c for c in mid], base, interior)) <= len(mid) - 1
    assert all(v not in base and v not in interior for r in rows for v in range(r * k, (r + 1) * k))


def check_spacing(k, mid):
    """Rule out Lemma R entirely on this middle pattern (TAU9 §4).
    Retained noncentral mirror pairs contribute m-j distinct noncentral images.
    The middle cycle depends only on the kept columns, so use the outer j pairs.
    """
    m = k // 2
    sites = [m * k + c for c in mid]
    for j in range(1, m):
        rows = tuple(range(j)) + tuple(range(k - j, k))
        for cols in combinations(range(k), 2 * j):
            kp, base, interior, _ = M8.build(k, rows, cols)
            small = M8.image(sites, base, interior)
            assert all(v // kp == kp // 2 for v in small)
            assert m - j + len(small) > kp - 2


def cycle_paths(cycle, chords):
    """Split a cycle at the ends of two crossing chords."""
    p, q = chords
    ends = [p[0], q[0], p[-1], q[-1]]
    cuts = [cycle.index(v) for v in ends]
    assert cuts == sorted(cuts)
    arcs = [cycle[i:j + 1] for i, j in zip(cuts, cuts[1:])]
    return arcs + [cycle[cuts[-1]:] + cycle[:cuts[0] + 1], p, q]


def detour(k, T, sites):
    """Try each pair from outside in. Normalize its hit to (r,1) by strip shift."""
    m = k // 2
    for r in range(1, m):
        g = next(g for g in M7.CTX["auts"] if g[sites[r]] == r * k + 1)
        inv = {v: u for u, v in g.items()}
        S = {g[v] for v in T}
        row = [r * k + c for c in range(k)]
        other = [(k - 1 - r) * k + c for c in range(k)]
        bypass = [(r - 1) * k + c for c in range(3)]
        free = sorted(set(range(k)) - {v % k for v in S})
        assert len(free) >= 2
        if S.isdisjoint(bypass):
            cycle = row[:1] + bypass + row[2:] + other
            chords = [[i * k + c for i in range(r, k - r)] for c in free[:2]]
            break
        assert g[sites[r - 1]] in bypass
    else:
        # Here g normalizes the innermost pair and S is its image of T.
        assert k == 5
        assert S in ({0, 6, 13}, {2, 6, 14})
        cycle = [5, 10, 11, 12, 7, 8, 9, 15, 16, 17, 18, 19]
        d, e = free
        assert d in (0, 2) and e in (3, 4)
        chords = [[10 + d, 15 + d], [5 + e, 10 + e, 15 + e]]
        r = 0  # inward detour
    paths = [[inv[v] for v in P] for P in cycle_paths(cycle, chords)]
    return r, paths


def check_orbits(k, expected):
    M7.setup(k)
    m = k // 2
    # The strip shift acts regularly on the outer pair. Normalize its hit to 0.
    assert {g[0] for g in M7.CTX["auts"]} == {r * k + c for r in (0, k - 1) for c in range(k)}
    choices = [[r * k + c for r in (p, k - 1 - p) for c in range(k)] for p in range(1, m)]
    merges = replayed = 0
    bypasses = Counter()
    for mid in combinations(range(k), m - 1):
        pair = close_pair(k, mid)
        if pair:
            check_merge(k, mid, pair)
            kp, base, interior, _ = M8.build(k, (0, k - 1), pair)
        else:
            check_spacing(k, mid)
        center = tuple(m * k + c for c in mid)
        for picks in product(*choices):
            sites = (0,) + picks
            T = sites + center
            if not M7.characterised(k, T):
                continue
            if pair:
                assert len(M8.image(T, base, interior)) <= kp - 2
                merges += 1
                continue
            r, paths = detour(k, T, sites)
            assert all(len(set(P)) == len(P) for P in paths)
            witness = {tuple(sorted((P[0], P[-1]))): P for P in paths}
            check = ep2.verify_k4(M7.CTX["adjH"], witness)
            assert check is not None and check[0].isdisjoint(T)
            replayed += M7.replay(T, paths)
            bypasses[r] += 1
    rest = sum(bypasses.values())
    assert (merges + rest, merges, rest) == expected
    assert replayed == 2 * k * rest
    assert not bypasses[0] or k == 5
    print(f"k={k} Q orbits={merges + rest} merged={merges} remaining={rest}")
    print(f"  inward={bypasses[0]} outward by row={sorted((r, n) for r, n in bypasses.items() if r)}"
          f" verified images={replayed}")


def main():
    check_orbits(5, (12, 0, 12))
    check_orbits(7, (912, 600, 312))
    check_orbits(9, (93280, 90208, 3072))
    gaps = Counter()
    for mid in combinations(range(11), 4):
        pair = close_pair(11, mid)
        assert pair is not None
        check_merge(11, mid, pair)
        gaps[(pair[1] - pair[0]) % 11] += 1
    assert sum(gaps.values()) == 330
    print(f"k=11 middle patterns merged=330 chosen gap counts={sorted(gaps.items())}")


if __name__ == "__main__":
    main()
