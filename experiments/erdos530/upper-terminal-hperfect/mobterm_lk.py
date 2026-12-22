"""A level for EP2 hosts with separated Sidon pads. Run python3 -B mobterm_lk.py."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

import numpy as np
import mobterm


def site_counts(sites):
    sums, diffs = Counter(), Counter()
    for a, b in combinations(sorted(sites), 2):
        sums[a + b] += 1
        diffs[b - a] += 1
    return sums, diffs


def choose_level(sites, D, sums, diffs):
    """First L meeting the three sufficient tests of MOBTERM_LK."""
    n = len(sites)
    W = max(map(abs, sites))
    B = 4 * (W + D) + 1
    load = max(sums.values(), default=0) + max(diffs.values(), default=0)
    counts = (sums[0], sums[5], diffs[1], diffs[D])
    L = 7
    while True:
        _, _, _, T4, T5 = mobterm.thresholds(L, "final")
        if load < T4 and (n - 1) * load < 3 * T5:
            m = sum(max(0, T4 - c) for c in counts)
            indices = mobterm.sidon_et(m)
            top = max(indices, default=0)
            H = max(W, 343 + D, 2 * B * top + D)
            if 4 * H < L ** 16 // 12:
                return L, B, [i + top for i in indices], load
        L += 1


def check_band(indices):
    """Check the actual positive differences, including collisions from three-term APs."""
    assert indices == sorted(set(indices))
    if not indices:
        return
    assert indices[-1] < 2 * indices[0]
    seen = bytearray(indices[-1] - indices[0] + 1)
    for i, b in enumerate(indices):
        for a in indices[:i]:
            d = b - a
            assert not seen[d]
            seen[d] = 1


def separated_host(sites, D, L, B, indices):
    T4 = mobterm.thresholds(L, "final")[3]
    _, I, rec, old_pads, cls, shift, dummy = mobterm.build(sites, 5, D, T4, L)
    # mobterm.build uses t = e_i. Translate each magnitude by B * max(e_i).
    top = max(indices, default=0) // 2
    centers = iter(indices)
    pads = {}
    for key, pairs in old_pads.items():
        pads[key] = []
        for pair in pairs:
            t = next(centers)
            moved = tuple(v + B * top if v > 0 else v - B * top for v in pair)
            for v in moved:
                digit = (v + B // 2) // B
                assert abs(digit) == t and abs(v - digit * B) <= D
            assert mobterm.relation(*moved, 5, D) == [key]
            pads[key].append(moved)
        assert len(cls[key]) + len(pads[key]) >= T4
    assert next(centers, None) is None
    pad_sites = {v for pairs in pads.values() for pair in pairs for v in pair}
    core = set(sites) | pad_sites | set(I)
    assert len(core) == len(sites) + 2 * len(indices) + 8
    A = L ** 16 // 12
    assert 4 * max(map(abs, set(sites) | pad_sites)) < A
    assert 3 * max(map(abs, pad_sites), default=0) < A
    assert min(core) + shift == 1 and dummy + shift == L ** 16
    vertices = sorted(core)
    assert dummy > vertices[-1] + vertices[-2] - vertices[0]
    assert len({a + b for a, b in combinations_with_replacement(I, 2)}) == 36
    return sorted(core | {dummy}), I, rec, pads, cls, shift, dummy


def count_quads(vertices):
    """Count equal sums of distinct unordered pairs directly on the integer sites."""
    n = len(vertices)
    pairs = comb(n, 2)
    # Bound both the signed site sums and the sum of r(s)*(r(s)-1).
    assert 2 * max(map(abs, vertices)) < 2 ** 63 and pairs * pairs < 2 ** 63
    sites = np.asarray(vertices, dtype=np.int64)
    values = np.empty(pairs, dtype=np.int64)
    start = 0
    for i in range(1, n):
        np.add(sites[i], sites[:i], out=values[start:start + i])
        start += i
    assert start == pairs
    values.sort()
    boundaries = np.flatnonzero(np.r_[True, values[:-1] != values[1:], True])
    sizes = np.diff(boundaries)
    return int(sizes @ (sizes - 1)) // 2


def check_pad_quads(U, sums, cls, pads):
    """Exhaust the actual U; the counted X–pad and pad-only witnesses all contain edges."""
    on_x = sum(comb(r, 2) for r in sums.values())
    mixed = sum(len(pads[key]) * len(cls[key]) for key in cls)
    on_pads = sum(comb(len(group), 2) for group in pads.values())
    total = count_quads(U)
    assert total == on_x + mixed + on_pads
    print(f"  all U four-sets={total}: X={on_x}, mixed={mixed}, pads={on_pads}; "
          "edge-free touching pads=0", flush=True)


def check_queries(C, I, rec, expected, T4):
    """Certify the lexicographic queries using every four-set incident to a recorded site."""
    target = set(I)
    records = {tuple(sorted(pair)): key for key, pair in rec.items()}
    # A solitary recorded digit cannot cancel. The dummy test in separated_host
    # excludes the dummy. Thus some pair in combinations(I,2) sees every such quad.
    quads = set()
    for a, b in combinations(I, 2):
        rest = set(C) - {a, b}
        for c in rest:
            for d in (a + b - c, c + (b - a), c - (b - a)):
                if c < d and d in rest:
                    quads.add(frozenset((a, b, c, d)))

    for pair in sorted(records):
        counts = Counter(p for q in quads for p in combinations(sorted(q), 2)
                         if p[0] in target or p[1] in target)
        assert min(p for p, count in counts.items() if count >= T4) == pair
        # Every pair without a record has larger first site.
        assert pair[0] < min(set(C) - set(I))
        chosen = frozenset(pair)
        edges = {q - chosen for q in quads if chosen <= q}
        assert edges == {e for e, key in expected.items() if key == records[pair]}
        quads = {q for q in quads if q.isdisjoint(chosen) and
                 all(frozenset(p) not in edges for p in combinations(q, 2))}
        target.difference_update(chosen)
    assert not target and not quads


def check_record_exceptions():
    # Each endpoint is h*A + b + c*D. With no carry between high digits,
    # enumerate the positive integral D at which two target pair sums coincide.
    forms = [(-1, 0, 0), (1, 0, 0), (-2, -7, 0), (2, 12, 0),
             (-3, -49, 0), (-3, -48, 0), (-4, -343, 0), (-4, -343, 1)]
    sums = [tuple(x + y for x, y in zip(u, v))
            for u, v in combinations_with_replacement(forms, 2)]
    assert len(set(sums)) == len(sums) == 36
    bad = set()
    for (h, b, c), (j, e, f) in combinations(sums, 2):
        if h == j and c != f and (e - b) % (c - f) == 0:
            value = (e - b) // (c - f)
            if value > 0:
                bad.add(value)
    assert sorted(bad) == [1, 252, 253, 254, 282, 283, 287, 288, 331, 336]
    assert all(d % 18 != 11 for d in bad)
    print(f"Excluded positive D for the eight recorded sites: {sorted(bad)}", flush=True)


def check_terminal_estimates(L, num_sites, max_sum, max_diff):
    """MOBTERM's ancillary estimates (T0)–(T4), using the pad digits for (T3)."""
    J = 12 * L ** 2
    Q4 = 24 * L ** 11
    _, _, _, T4, T5 = mobterm.thresholds(L, "final")
    assert 2 * T4 <= num_sites <= 130 * L ** 2
    assert num_sites <= 24 * L ** 8 and 8 * L <= 12 * (num_sites + 8)
    assert num_sites * T5 <= 4 * Q4
    assert num_sites ** 4 <= 1040 ** 2 * L ** 25
    assert 2 * max(max_sum, 4) + 3 <= J and max(max_diff, 4) + 1 <= J
    assert comb(num_sites, 2) <= 4 * Q4
    assert num_sites ** 2 <= 96 * 24 ** 3 * L ** 14


def run(k):
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    D = 9 * (k + 10) + 2
    Wk = (3 + 9 * (k + 12)) * D
    assert sums_used == [0, 5] and lengths == [1, D]
    assert all(3 * D <= abs(x) < Wk for x in sites)
    sums, diffs = site_counts(sites)
    L, B, indices, load = choose_level(sites, D, sums, diffs)
    check_band(indices)
    C, I, rec, pads, cls, shift, dummy = separated_host(sites, D, L, B, indices)
    T1, _, _, T4, T5 = mobterm.thresholds(L, "final")
    vertex_bound = (len(sites) - 1) * load // 3
    assert load < T4 and vertex_bound < T5
    reference_rows = {
        3: (8, 161, 3929, 130, 1024, 6933, 524288),
        5: (8, 487, 3589, 393, 1024, 63666, 524288),
        7: (8, 989, 3065, 839, 1024, 276310, 524288),
        9: (10, 1667, 4661, 1479, 1600, 821338, 1024000),
    }
    assert (L, len(sites), len(indices), load, T4, vertex_bound, T5) == reference_rows[k]
    expected = {frozenset(pair): key for key in rec for pair in cls[key] + pads[key]}
    assert len(expected) == sum(len(cls[key]) + len(pads[key]) for key in rec)
    assert all(mobterm.relation(*edge, 5, D) == [key] for edge, key in expected.items())
    degrees = Counter(v for edge in expected for v in edge)
    assert max(degrees.values()) == 4 < T1 and degrees[dummy] == 0
    print(f"k={k} L={L} |X|={len(sites)} pads={len(indices)} |C|={len(C)} "
          f"sum/diff maxima={max(sums.values())}/{max(diffs.values())} "
          f"pair bound={load} < {T4}, vertex bound={vertex_bound} < {T5}", flush=True)
    check_pad_quads(sorted(set(C) - set(I)), sums, cls, pads)
    check_queries(C, I, rec, expected, T4)
    check_terminal_estimates(L, len(C) - len(I), max(sums.values()), max(diffs.values()))
    if k <= 7:
        U, _, F, E, origin, steps, _ = mobterm.refine(
            [c + shift for c in C], [v + shift for v in I], L, table="final")
        assert steps == 5 and set(F) == {v + shift for v in I}
        assert set(U) == {v + shift for v in C if v not in I}
        assert {frozenset(v - shift for v in e) for e in E} == set(expected)
        for edge, (tag, query) in origin.items():
            key = expected[frozenset(v - shift for v in edge)]
            assert tag == "4yes" and set(query) == {v + shift for v in rec[key]}
        print(f"  refiner: four Yes queries, zero deletions, {len(E)} edges "
              f"({len(E) - len(indices)} on X), isolated dummy", flush=True)
    else:
        print(f"  query certificate: four Yes queries, zero deletions, {len(expected)} edges "
              f"({len(expected) - len(indices)} on X), isolated dummy", flush=True)


if __name__ == "__main__":
    check_record_exceptions()
    for size in (3, 5, 7, 9):
        run(size)
    print("ALL CHECKS PASSED")
