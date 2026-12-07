#!/usr/bin/env python3
"""Finite checks for experiments/erdos944/square-2x2-proof/NOTES.md (standard library only).

Run:  python3 -B check.py        (s = 2..8 by default; pass a different maximum as argv[1])

G_s = squareGraph s 2 2 on Z_N, N = 4s^2+1: x ~ y iff x != y and y - x is not
i + 2s*j (mod N) for any |i|, |j| < s.  Every claim checked here is also proved on paper
in NOTES.md; the script is a cross-check (label: computation).
"""
import sys


def far_set(s):
    N = 4 * s * s + 1
    near = {(i + 2 * s * j) % N for i in range(-s + 1, s) for j in range(-s + 1, s)}
    return N, {d for d in range(1, N) if d not in near}


def check_L1(s):
    """L1: F = B ∪ 2sB (disjoint, |F| = 4s), B = {2s^2+t : -s < t <= s}; 2F = O ∪ 2sO."""
    N, F = far_set(s)
    B = {(2 * s * s + t) % N for t in range(-s + 1, s + 1)}
    B2 = {(2 * s * b) % N for b in B}
    assert len(F) == 4 * s and F == B | B2 and not (B & B2)
    O = {o % N for o in range(-(2 * s - 1), 2 * s, 2)}
    O2 = {(2 * s * o) % N for o in O}
    assert {(2 * f) % N for f in F} == O | O2 and not (O & O2)
    return O | O2


def model_adj(s, p, q, wrap=True):
    """L2: the six edge rules of G' - v on the window [0,2s)^2 (wrap=False drops R3 and C3)."""
    (a, b), (c, d) = p, q
    if b == d and (a - c) % 2:
        return True                                   # R1
    if a == c and (b - d) % 2:
        return True                                   # C1
    for (x, y), (z, w) in ((p, q), (q, p)):
        if w == y + 1 and z < x and (x - z) % 2:
            return True                               # R2
        if wrap and y == 2 * s - 1 and w == 0 and z <= x - 2 and (x - z) % 2 == 0:
            return True                               # R3
        if z == x - 1 and w < y and (y - w) % 2:
            return True                               # C2
        if wrap and x == 0 and z == 2 * s - 1 and w <= y - 2 and (y - w) % 2 == 0:
            return True                               # C3
    return False


def check_L2_L3(s, E):
    """L2: G' - v equals the grid model (v = N-1, x = a + 2s b).
    L3: each 2x2 cell {2l,2l+1}x{2k,2k+1} is a K4; the four parity classes are independent."""
    N = 4 * s * s + 1
    pts = [(a, b) for b in range(2 * s) for a in range(2 * s)]
    idx = {p: p[0] + 2 * s * p[1] for p in pts}
    assert sorted(idx.values()) == list(range(N - 1))
    for p in pts:
        for q in pts:
            if p < q:
                g = (idx[p] - idx[q]) % N in E
                assert g == model_adj(s, p, q), (s, p, q)
    for l in range(s):
        for k in range(s):
            cell = [(2 * l + e, 2 * k + f) for e in (0, 1) for f in (0, 1)]
            for i in range(4):
                for j in range(i + 1, 4):
                    assert model_adj(s, cell[i], cell[j])
    for pa in (0, 1):
        for pb in (0, 1):
            cls = [p for p in pts if p[0] % 2 == pa and p[1] % 2 == pb]
            assert len(cls) == s * s
            assert not any(model_adj(s, p, q) for p in cls for q in cls if p < q)


def check_tiles_B(s, E):
    """Tile partition and (B): Z_N minus {v} is the disjoint union of the four parity classes,
    each a translate of the tile {i + 2s j : 0 <= i, j < s} (in G coordinates); every vertex
    outside a tile has >= s neighbours in it, with equality attained."""
    N, F = far_set(s)
    tile = {(i + 2 * s * j) % N for i in range(s) for j in range(s)}
    parts = [{(t + c) % N for t in tile} for c in (1, s + 1, 2 * s * s + 1, 2 * s * s + s + 1)]
    union = set().union(*parts)
    assert sum(map(len, parts)) == 4 * s * s and union == set(range(1, N))
    for P in parts:
        assert not any((x - y) % N in F for x in P for y in P if x != y)
    m = min(sum(1 for t in tile if (x - t) % N in F) for x in range(N) if x not in tile)
    assert m == s, (s, m)


def edges(s, T):
    N, F = far_set(s)
    T = list(T)
    return sum(1 for i in range(len(T)) for j in range(i + 1, len(T)) if (T[i] - T[j]) % N in F)


def contains_tile(s, T):
    N, _ = far_set(s)
    tile = [(i + 2 * s * j) % N for i in range(s) for j in range(s)]
    Ts = {x % N for x in T}
    return any(all((t + c) % N in Ts for t in tile) for c in range(N))


def check_remarks():
    """NOTES §8 remarks (computation)."""
    # (a) extremal sets (exactly s edges) that contain no tile translate
    A3 = [0, 1, 2, 3, 13, 14, 15, 25, 26, 27]
    P3 = list(range(0, 19, 2))
    B4 = [0, 1, 2, 3, 4, 17, 18, 19, 20, 25, 26, 27, 28, 41, 42, 43, 44]
    for s, T in ((3, A3), (3, P3), (4, B4)):
        assert len(set(T)) == s * s + 1 and edges(s, T) == s and not contains_tile(s, T)
    # B4 = tile [1,4] x [2,5] with row j = 4 moved to row j = 0, plus (0, 0)   (x = i + 2sj)
    assert set(B4) == {(i + 8 * j) % 65 for j in (0, 2, 3, 5) for i in range(1, 5)} | {0}
    # (b) the progression {0, 2, ..., 2s^2} spans these numbers of edges for s = 2..10
    assert [edges(s, range(0, 2 * s * s + 1, 2)) for s in range(2, 11)] == \
        [7, 3, 39, 6, 120, 10, 274, 15, 525]
    # (c) maximum degree inside P3 is 2 < s = 3
    N, F = far_set(3)
    assert max(sum(1 for y in P3 if (x - y) % N in F) for x in P3) == 2
    # (d) without the wrap rules R3/C3 the grid model has (s^2+1)-sets with < s edges
    W2 = [(0, 0), (1, 0), (3, 1), (1, 2), (3, 3)]
    W3 = [(0, 0), (1, 0), (2, 0), (4, 1), (0, 2), (2, 2), (4, 3), (0, 4), (2, 4), (4, 5)]
    for s, T, e_nowrap in ((2, W2, 1), (3, W3, 2)):
        pairs = [(p, q) for i, p in enumerate(T) for q in T[i + 1:]]
        assert sum(model_adj(s, p, q, wrap=False) for p, q in pairs) == e_nowrap
        assert sum(model_adj(s, p, q) for p, q in pairs) >= s
    print("remarks (a)-(d) of NOTES §8: ok")


def main():
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for s in range(2, smax + 1):
        E = check_L1(s)
        check_L2_L3(s, E)
        check_tiles_B(s, E)
        print(f"s={s}: L1 (far offsets), L2 (grid model), L3 (K4 cells, parity classes), "
              f"tile partition and (B) min = s: ok")
    check_remarks()


if __name__ == "__main__":
    main()
