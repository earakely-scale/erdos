"""Four-column identity on small transversal-Sidon block systems (exact integers).

Run:  python3 -IB experiments/erdos530/upper-block-34/four-column/enumerate_systems.py

For a block partition of {0..7} and a column count L, a fibre is (column x, type P) with
options {x + b L : b in P}.  The script enumerates EVERY family of pairwise disjoint fibres,
up to a stated size, all of whose transversals are integer Sidon sets (repeated summands
allowed), and checks on each one the statements of NOTES.md:

  (T1) the crossed identity  sum_d r_PQ(d) r_RS(d - jL) = sum_d r_PR(d) r_QS(d - jL),
       both sides computed from pair-difference histograms, and pattern by pattern from a
       direct four-fold loop;
  (L2) r_PQ(d) <= 1 unless P = Q and d = 0; at most 14 ordered same-column pairs; the
       forbidden non-degenerate quadruples and midpoint triples do not occur;
  (T3) the explicit formula for every degenerate pattern.

A window of u columns selects a subfamily, which is again a valid family and is therefore
enumerated itself whenever sizes are not capped; so the windowed statements are covered.
"""

from collections import Counter
from itertools import product

PATTERNS = {}


def pattern(f, g, h, k):
    """Coincidence pattern of a quadruple, as a tuple of position classes."""
    key = (f == g, f == h, f == k, g == h, g == k, h == k)
    if key not in PATTERNS:
        classes = []
        for pos, item in enumerate((f, g, h, k)):
            for cl in classes:
                if cl[1] == item:
                    cl[0].append(pos + 1)
                    break
            else:
                classes.append(([pos + 1], item))
        PATTERNS[key] = tuple(sorted(tuple(c[0]) for c in classes))
    return PATTERNS[key]


def crossed(pat):
    swap = {1: 1, 2: 3, 3: 2, 4: 4}
    return tuple(sorted(tuple(sorted(swap[i] for i in cl)) for cl in pat))


def sidon(points):
    seen = set()
    for i, a in enumerate(points):
        for b in points[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def families(types, L, cap):
    """All disjoint families with every transversal Sidon, of size <= cap (DFS; the
    property is hereditary, so pruning loses nothing)."""
    options = [(x, p) for x in range(L) for p in range(len(types))]
    phys = [tuple(x + b * L for b in types[p]) for x, p in options]

    def rec(start, chosen, used):
        yield tuple(options[i] for i in chosen)
        if len(chosen) == cap:
            return
        for i in range(start, len(options)):
            if used & set(phys[i]):
                continue
            new = chosen + [i]
            if all(sidon(t) for t in product(*(phys[j] for j in new))):
                yield from rec(i + 1, new, used | set(phys[i]))

    yield from rec(0, [], set())


def check_family(fam, types, L, stats):
    n, T = len(fam), len(types)
    a = Counter(p for _, p in fam)
    # pair-difference histograms r[(P,Q)][d]
    r = {}
    for (x, p) in fam:
        for (y, q) in fam:
            r.setdefault((p, q), Counter())[x - y] += 1
    for (p, q), hist in r.items():
        for d, c in hist.items():
            if p == q and d == 0:
                assert c == a[p]
            else:
                assert c == 1, "Lemma 2(i) fails"
    same_col = Counter()          # ordered pairs of distinct fibres in one column
    for i, (x, p) in enumerate(fam):
        for j, (y, q) in enumerate(fam):
            if i != j and x == y:
                assert p != q and not set(types[p]) & set(types[q])
                same_col[(p, q)] += 1
    assert sum(same_col.values()) <= 14, "Lemma 2(ii) fails"
    stats["max same-column pairs"] = max(stats["max same-column pairs"], sum(same_col.values()))
    mid = Counter()               # (f; g, h) distinct with 2 x_f = x_g + x_h + jL
    for i, (x, p) in enumerate(fam):
        for j, (y, q) in enumerate(fam):
            for k, (z, s) in enumerate(fam):
                if len({i, j, k}) == 3 and (2 * x - y - z) % L == 0:
                    jj = (2 * x - y - z) // L
                    # forbidden if one option a of f works: 2a - b - c = -jj
                    assert not any(2 * aa - b - c == -jj for aa in types[p]
                                   for b in types[q] for c in types[s]), "Lemma 2(iv) fails"
                    mid[(p, q, s, jj)] += 1
                    stats["midpoint triples"] += 1
    # direct four-fold loop
    direct = Counter()
    idx = range(n)
    for f, g, h, k in product(idx, repeat=4):
        e = fam[f][0] - fam[g][0] - fam[h][0] + fam[k][0]
        if e % L:
            continue
        j = e // L
        P, Q, R, S = fam[f][1], fam[g][1], fam[h][1], fam[k][1]
        pat = pattern(f, g, h, k)
        direct[(P, Q, R, S, j, pat)] += 1
        if len(pat) == 4:
            forbidden = any(aa - b - c + d == -j for aa in types[P] for b in types[Q]
                            for c in types[R] for d in types[S])
            assert not forbidden, "Lemma 2(iii) fails"
            stats["non-degenerate quadruples"] += 1
    total = Counter()
    for (P, Q, R, S, j, pat), c in direct.items():
        total[(P, Q, R, S, j)] += c
    # (T1) pattern by pattern, and through the histograms
    for (P, Q, R, S, j, pat), c in direct.items():
        assert direct[(P, R, Q, S, j, crossed(pat))] == c, "pattern identity fails"
        stats["pattern comparisons"] += 1
    empty = Counter()
    present = sorted(a)           # for an absent type every count below is 0 = 0
    for P, Q, R, S in product(present, repeat=4):
        for j in (-1, 0, 1):
            lhs = sum(c * r.get((R, S), empty)[d - j * L] for d, c in r.get((P, Q), empty).items())
            rhs = sum(c * r.get((Q, S), empty)[d - j * L] for d, c in r.get((P, R), empty).items())
            tot = total[(P, Q, R, S, j)]
            if lhs != rhs or lhs != tot:
                stats["mismatches"] += 1
            stats["identity comparisons"] += 1
            if j:
                continue
            # (T3) explicit degenerate terms at j = 0
            e = lambda *t: int(all(x == t[0] for x in t))
            sc = same_col
            formula = {
                ((1, 2), (3, 4)): e(P, Q) * e(R, S) * (a[P] * a[R] - e(P, R) * a[P]),
                ((1, 3), (2, 4)): e(P, R) * e(Q, S) * (a[P] * a[Q] - e(P, Q) * a[P]),
                ((1, 2, 3, 4),): e(P, Q, R, S) * a[P],
                ((1, 4), (2, 3)): e(P, S) * e(Q, R) * sc[(P, Q)],
                ((1, 2), (3,), (4,)): e(P, Q) * (a[P] - e(P, R) - e(P, S)) * sc[(R, S)],
                ((1,), (2,), (3, 4)): e(R, S) * (a[R] - e(R, P) - e(R, Q)) * sc[(P, Q)],
                ((1, 3), (2,), (4,)): e(P, R) * (a[P] - e(P, Q) - e(P, S)) * sc[(Q, S)],
                ((1,), (2, 4), (3,)): e(Q, S) * (a[Q] - e(Q, P) - e(Q, R)) * sc[(P, R)],
                ((1, 2, 3), (4,)): e(P, Q, R) * sc[(P, S)],
                ((1, 2, 4), (3,)): e(P, Q, S) * sc[(P, R)],
                ((1, 3, 4), (2,)): e(P, R, S) * sc[(P, Q)],
                ((1,), (2, 3, 4)): e(Q, R, S) * sc[(Q, P)],
                ((1, 4), (2,), (3,)): e(P, S) * mid[(P, Q, R, 0)],
                ((1,), (2, 3), (4,)): e(Q, R) * mid[(Q, P, S, 0)],
            }
            for pat, value in formula.items():
                assert direct[(P, Q, R, S, 0, pat)] == value, ("degenerate formula fails", pat)
                stats["formula comparisons"] += 1


def run(name, types, L, cap):
    stats = Counter()
    sizes = Counter()
    for fam in families(types, L, cap):
        sizes[len(fam)] += 1
        check_family(fam, types, L, stats)
    print(f"{name}  L={L}  sizes<= {cap}: families by size {dict(sorted(sizes.items()))}", flush=True)
    print("   ", {k: stats[k] for k in ("identity comparisons", "pattern comparisons",
          "formula comparisons", "non-degenerate quadruples", "midpoint triples",
          "max same-column pairs")}, " mismatches:", stats["mismatches"])
    assert stats["mismatches"] == 0
    return sum(sizes.values()), stats["mismatches"]


if __name__ == "__main__":
    worst = ((0, 4), (1, 5), (2,), (3,), (6,), (7,))
    mixed = ((0, 1), (3, 4), (5, 7), (2,), (6,))
    total = bad = 0
    for name, types, L, cap in (
            ("04|15|2|3|6|7", worst, 2, 99),
            ("04|15|2|3|6|7", worst, 3, 99),
            ("04|15|2|3|6|7", worst, 4, 4),
            ("04|15|2|3|6|7", worst, 6, 3),
            ("01|34|57|2|6", mixed, 3, 99)):
        t, b = run(name, types, L, cap)
        total += t
        bad += b
    print("families enumerated:", total, " mismatches:", bad)
