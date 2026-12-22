"""Two-stage replays for MOBTERM. Run python3 -B reachmob.py in this directory."""
from itertools import combinations_with_replacement
from math import comb, isqrt

import numpy as np

import mobterm
from reach_fastrefine import refine, thresholds


def active_layout(pad_counts, D, M):
    """Use the same four marks, with enough pads to query them at the preceding level."""
    A = M // 12
    marks = {
        ("R", 0): (-A, A),
        ("R", 5): (-2 * A - 7, 2 * A + 12),
        ("T", 1): (-3 * A - 49, -3 * A - 48),
        ("T", D): (-4 * A - 343, -4 * A - 343 + D),
    }
    indices = mobterm.sidon_et(sum(pad_counts.values()))
    h = indices[-1]
    centers = iter(149 * (h + e) for e in indices)
    pads = {}
    for label, count in pad_counts.items():
        kind, value = label
        pads[label] = []
        for _ in range(count):
            t = next(centers)
            pair = (value - t, t) if kind == "R" else (t, t + value)
            pads[label].append(pair)
    assert next(centers, None) is None
    assert 3 * max(abs(v) for pairs in pads.values() for p in pairs for v in p) < A
    return marks, pads


def make_row(k, active):
    _, _, _, _, paths, X, sums, gaps, _ = mobterm.ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    assert all((len(path) - 1) % 2 == 1 for path in paths.values())
    core_edges = {frozenset(pair) for path in paths.values() for pair in zip(path, path[1:])}
    D = gaps[1]
    ell, L = (26, 6) if active else (49, 7)
    M = ell**8
    assert (L - 1)**16 < M <= L**16
    pad_threshold = ell**2 if active else thresholds(L, "final")[3]
    # MOBTERM supplies the routed core, class memberships and padding deficits on every row.
    C, I, marks, pads, classes, shift, _ = mobterm.build(X, sums[1], D, pad_threshold, 7)
    if active:
        marks, pads = active_layout({label: len(pairs) for label, pairs in pads.items()}, D, M)
        I = sorted(v for pair in marks.values() for v in pair)
        sites = set(X) | set(I) | {v for pairs in pads.values() for pair in pairs for v in pair}
        shift = 1 - min(sites)
        assert max(sites) < M - shift
        C = sorted(sites | {M - shift})

    assert len(C) == len(X) + 2 * sum(map(len, pads.values())) + 8 + 1
    assert len(I) == 8 and len({a + b for a, b in combinations_with_replacement(I, 2)}) == 36
    assert core_edges == {frozenset(pair) for pairs in classes.values() for pair in pairs}
    assert min(C) + shift == 1 and max(C) + shift == M
    assert 5 * len(C) < 4 * ell**4  # Even C cannot hold the 4/5-density target.
    assert all(len(classes[c]) + len(pads[c]) == pad_threshold for c in marks)
    # The desired origin of every core and pad edge, now in the actual [1,M] coordinates.
    expected = {}
    for label, (a, b) in marks.items():
        for u, v in classes[label] + pads[label]:
            edge = frozenset((u + shift, v + shift))
            assert edge not in expected
            expected[edge] = ("4yes", (a + shift, b + shift))
    return ([c + shift for c in C], [v + shift for v in I], {x + shift for x in X},
            expected, ell, L)


def nonedge_peak(U, adj, difference):
    """Largest multiplicity among unordered nonedges, by sorting exact integer keys."""
    vertices = sorted(U)
    n = len(vertices)
    assert vertices[0] >= 1 and 2 * vertices[-1] < 2**63
    v = np.array(vertices, dtype=np.int64)
    index = {x: i for i, x in enumerate(vertices)}
    edge_count = sum(len(adj[x]) for x in U) // 2
    keys = np.empty(comb(n, 2) - edge_count, dtype=np.int64)
    start = 0
    op = np.subtract if difference else np.add
    for i, x in enumerate(vertices):
        earlier = [index[y] for y in adj[x] if y < x]
        partners = np.delete(v[:i], earlier) if earlier else v[:i]
        end = start + len(partners)
        op(x, partners, out=keys[start:end])
        start = end
    assert start == len(keys)
    keys.sort()
    boundaries = np.flatnonzero(np.r_[True, keys[1:] != keys[:-1], True])
    return int(np.diff(boundaries).max())


def replay(C, I, X, expected, ell, L, table, active_row):
    level = ell if table == "ordinary" else L
    U, adj, F, edges, origins, steps, nq = refine(C, I, level, table=table, check=True)
    queries = 4 if active_row or table == "final" else 0
    assert steps == queries + 1
    if queries:
        marks = sorted({tag[1] for tag in expected.values()})
        assert F == [v for pair in marks for v in pair]
        assert set(F) == set(I)
        assert origins == expected and edges == expected.keys()
        root = min(X)
        component = {root}
        stack = [root]
        while stack:
            new = adj[stack.pop()] - component
            component.update(new)
            stack.extend(new)
        assert component == X and X <= U
    else:
        assert not F and not edges and not origins
    assert U == set(C) - set(F)

    m = ell**4
    n = len(U)
    degree = max(len(adj[x]) for x in U)
    Q = 24 * m * L**3
    # (T0)-(T2'): all four-sets of the input bound the edge-free ones of U.
    assert n <= 24 * m and len(F) * level <= 12 * len(C)
    assert degree < min(level, L) and nq <= Q
    assert (n * n)**4 <= 1040**4 * ell**25  # w^4 = ell
    # (T3): every independent set uses only nonedges. Allow both orders and one diagonal.
    rs = nonedge_peak(U, adj, difference=False)
    rd = nonedge_peak(U, adj, difference=True)
    J = 3 * ell**2 if table == "ordinary" else 12 * ell
    assert max(2 * rs + 1, rd) <= J and comb(n, 2) <= 4 * Q
    if active_row:
        assert max(2 * rs + 1, rd) <= 12 * ell
    # (T4): the first term of the explicit final allowance covers all incidences.
    assert n * n * ell <= 96 * 24**3 * m**2
    if table == "ordinary":
        n0 = isqrt(36 * ell**9)  # floor(6 m^(9/8))
        Q1 = n0 * ell**3
        assert len(C) <= n0 and nq <= Q1 and comb(n, 2) <= 4 * Q1
        assert n**4 <= 39 * n0**3 * ell and n * n <= 100 * Q1
    # (T5) was checked per edge above and again by the refiner.
    print(f"  {table} level={level}: queries={queries} F={len(F)} U={n} "
          f"edges={len(edges)} degree={degree} input_quads={nq} "
          f"nonedge_sum/diff={rs}/{rd} J={J}", flush=True)
    return sorted(U | set(F))


def main():
    for active in (False, True):
        for k in (3, 5):
            C, I, X, expected, ell, L = make_row(k, active)
            core_size = sum(edge <= X for edge in expected)
            print(f"{'active' if active else 'published'} k={k} M={ell**8} "
                  f"sites={len(C)} core={len(X)} core_edges={core_size}", flush=True)
            next_C = replay(C, I, X, expected, ell, L, "ordinary", active)
            assert next_C == C
            replay(next_C, I, X, expected, ell, L, "final", active)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
