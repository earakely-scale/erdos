"""Explicit margins for the block-partition test (Theorem 3 of upper-fibre-dichotomy).

Exact rational arithmetic throughout.  For each partition P and a mixture
Q = sum_s lambda_s A_s that is positive definite, the window argument gives
mu <= (sqrt(C/8) + o(1)) m with C = w^T Q^{-1} w.  We report, at c = 3/4,
the largest certified C over the 4,106 certified partitions (an explicit
common margin), and at c = 89/100 whether every one of the 4,140 partitions
has a certificate with C/8 < beta^2 = 0.89^2/2.
"""
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "upper-fibre-dichotomy"))
from blocks import (partitions, weights, gap_matrix, mixture, positive_definite,  # noqa: E402
                    dot, multiply, directions)

DELETION = [Q(x, 100) for x in (55, 62, 30, 53, 62, 64, 28, 46)]
MIXTURES = (
    ((0, Q(1)),),
    ((0, Q(3, 4)), (1, Q(1, 4))),
    ((0, Q(3, 4)), (2, Q(1, 4))),
    ((0, Q(4, 5)), (2, Q(1, 5))),
    ((0, Q(17, 20)), (1, Q(3, 20))),
    ((0, Q(69, 100)), (1, Q(17, 100)), (2, Q(14, 100))),
    ((0, Q(3, 5)), (1, Q(2, 5))),
    ((0, Q(2, 3)), (1, Q(1, 3))),
    ((0, Q(2, 3)), (2, Q(1, 3))),
    ((0, Q(3, 5)), (1, Q(1, 5)), (2, Q(1, 5))),
    ((0, Q(1, 2)), (1, Q(1, 4)), (2, Q(1, 4))),
    ((0, Q(1, 2)), (1, Q(1, 2))),
    ((0, Q(1, 2)), (2, Q(1, 2))),
    ((0, Q(1, 2)), (3, Q(1, 2))),
    ((0, Q(2, 3)), (3, Q(1, 3))),
    ((0, Q(3, 4)), (3, Q(1, 4))),
    ((0, Q(1, 2)), (1, Q(1, 6)), (2, Q(1, 6)), (3, Q(1, 6))),
)


def solve(matrix, rhs):
    """Exact Gaussian elimination (matrix assumed positive definite)."""
    n = len(rhs)
    a = [list(row) + [b] for row, b in zip(matrix, rhs)]
    for i in range(n):
        p = a[i][i]
        for r in range(i + 1, n):
            f = a[r][i] / p
            for c in range(i, n + 1):
                a[r][c] -= f * a[i][c]
    x = [Q(0)] * n
    for i in reversed(range(n)):
        x[i] = (a[i][n] - sum(a[i][c] * x[c] for c in range(i + 1, n))) / a[i][i]
    return x


def best_certificate(p):
    w = weights(p, DELETION)
    mats = [gap_matrix(p, s) for s in range(8)]
    best = None
    for row in MIXTURES:
        q = mixture(mats, row)
        if not positive_definite(q):
            continue
        x = solve(q, w)
        assert multiply(q, x) == w
        c = dot(w, x)
        if best is None or c < best[0]:
            best = (c, row)
    return best


def main():
    beta34 = Q(9, 32)                 # beta^2 at c = 3/4
    beta89 = Q(89, 100) ** 2 / 2       # beta^2 at c = 89/100
    unresolved = set(directions())
    worst34 = Q(0)
    worst34_p = None
    worst89 = Q(0)
    worst89_p = None
    count = 0
    fails89 = []
    for p in partitions(tuple(range(8))):
        count += 1
        c, row = best_certificate(p)
        sq = c / 8
        if p in unresolved:
            assert sq >= beta34, p     # no certificate exists (constant profile beats it)
        else:
            assert sq < beta34, p
            if sq > worst34:
                worst34, worst34_p = sq, p
        if sq < beta89:
            if sq > worst89:
                worst89, worst89_p = sq, p
        else:
            fails89.append(p)
    assert count == 4140
    print("c=3/4: largest certified squared coefficient over the 4,106 partitions:",
          worst34, "~", float(worst34) ** 0.5, "at", worst34_p)
    print("   beta =", float(beta34) ** 0.5, "margin >", float(beta34) ** 0.5 - float(worst34) ** 0.5)
    print("c=89/100: partitions without certificate:", len(fails89))
    print("   largest certified squared coefficient:", float(worst89), "sqrt", float(worst89) ** 0.5,
          "at", worst89_p, "; beta =", float(beta89) ** 0.5)
    return worst34, worst89, fails89


if __name__ == "__main__":
    main()


def sum_matrix(pattern, total):
    return [[Q(int(total in {a + b for a in p for b in q}), 1) for q in pattern] for p in pattern]


def check_profiles_pass_sum_counts():
    """The 34 constant profiles also respect every distinct-sum count.

    For a constant profile alpha (normalised so that max_s alpha^T A_s alpha = 1),
    the limiting density of unordered pairs with a given physical sum in block-sum
    band sigma is at most (1/2) alpha^T S_sigma alpha, linear interpolation between
    adjacent bands.  We check (1/2) v^T S_sigma v <= max_s v^T A_s v exactly.
    """
    worst = Q(0)
    for p, v in directions().items():
        cap = max(dot(v, multiply(gap_matrix(p, s), v)) for s in range(8))
        top = max(dot(v, multiply(sum_matrix(p, t), v)) / 2 for t in range(15))
        assert top <= cap, p
        worst = max(worst, top / cap)
    print("34 profiles: largest sum-band load / difference capacity =", worst)


if __name__ == "__main__":
    check_profiles_pass_sum_counts()
