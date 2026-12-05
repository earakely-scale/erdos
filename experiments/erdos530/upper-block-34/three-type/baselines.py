"""The two baselines for the three-type system (04)|2|6 (NOTES.md §1), exact arithmetic, standard library.
1. Pair counting: single-shift budgets of v = (1,1,1) from the accepted blocks.gap_matrix, and a joint packing
   of all nine ordered type pairs with total mass 3 (the test of upper-block-34 Proposition 2).
2. The sqrt(2) constructions from one Sidon set in Z_m x Z_2 (Ruzsa's set modulo p(p-1), p = 3 mod 4),
   checked against the definition (every transversal Sidon)."""
import itertools, math, sys
from fractions import Fraction as Q
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "upper-fibre-dichotomy"))
from blocks import gap_matrix

PATTERN = ((0, 4), (2,), (6,))
NAMES = "AXY"
v = (1, 1, 1)
budgets = []
for s in range(8):
    G = gap_matrix(PATTERN, s)
    budgets.append(sum(v[i] * G[i][j] * v[j] for i in range(3) for j in range(3)))
print("single-shift budgets of (1,1,1) at s = 0..7:", [str(b) for b in budgets])
assert budgets == [3, 0, 3, 0, 2, 0, 1, 0]
for s in (0, 2, 4):
    print("  s = %d quadratic form:" % s, [[str(x) for x in row] for row in gap_matrix(PATTERN, s)])

K = {(P, R): frozenset(b - c for b in PATTERN[i] for c in PATTERN[j])
     for i, P in enumerate(NAMES) for j, R in enumerate(NAMES)}
packings = [["AA", "AX"], ["XX", "XA", "XY", "YX"], ["YY", "AY", "YA"]]
used = []
for p in packings:
    sets = [K[(t[0], t[1])] for t in p]
    assert all(a.isdisjoint(b) for a, b in itertools.combinations(sets, 2)), p
    used += p
assert sorted(used) == sorted(a + b for a in NAMES for b in NAMES)
print("joint packing: %d packings of mass 1 cover each of the 9 ordered type pairs once; total mass %d = budget at s = 0"
      % (len(packings), len(packings)))

def admissible(L, A, X, Y):
    fibres = [(a, a + 4 * L) for a in A] + [(x + 2 * L,) for x in X] + [(y + 6 * L,) for y in Y]
    opts = [(p, i) for i, f in enumerate(fibres) for p in f]
    bysum = {}
    for (p, i), (q, j) in itertools.combinations_with_replacement(opts, 2):
        if i == j and p != q: continue
        bysum.setdefault(p + q, []).append(((p, i), (q, j)))
    for lst in bysum.values():
        for (a, b), (c, d) in itertools.combinations(lst, 2):
            ch = {}
            if all(ch.setdefault(i, p) == p for (p, i) in (a, b, c, d)): return False
    return True

def ruzsa(p):
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(1, p)}) == p - 1)
    n = p * (p - 1)
    S = [next(x for x in range(n) if x % (p - 1) == i % (p - 1) and x % p == pow(g, i, p)) for i in range(1, p)]
    sums = [(a + b) % n for a, b in itertools.combinations_with_replacement(S, 2)]
    assert len(set(sums)) == len(sums)                       # Sidon modulo p(p-1)
    return S
for p in (7, 11, 19, 23, 31):
    S, m = ruzsa(p), p * (p - 1) // 2                        # m odd, so Z_2m = Z_m x Z_2 by x -> (x mod m, x mod 2)
    S0, S1 = sorted(x % m for x in S if x % 2 == 0), sorted(x % m for x in S if x % 2 == 1)
    first = admissible(m, S0, S1[0::2], S1[1::2])            # A = S0, X and Y split S1
    second = admissible(m, [], S0, S1)                       # A empty, X = S0, Y = S1
    assert first and second
    print("p = %2d  L = m = %3d  slices %d + %d  admissible: %s (A = S0, X ⊔ Y = S1), %s (A = ∅, X = S0, Y = S1)"
          "  total/sqrt(L) = %.4f" % (p, m, len(S0), len(S1), first, second, (p - 1) / math.sqrt(m)))
print("baselines: all checks passed")
