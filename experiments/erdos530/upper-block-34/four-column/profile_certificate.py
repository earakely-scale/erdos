"""Exact check: two constant profiles of (04)|(15)|2|3|6|7, the accepted (1,1,1,1,1,1) and the
near-optimal (18,17,19,13,20,15), are consistent with the four-column constraint in the packing
model of NOTES.md, section 3.

Run:  python3 -IB experiments/erdos530/upper-block-34/four-column/profile_certificate.py

Standard library, exact rationals.  The certificate (certificate.json) gives, for each
residue class c mod 4 of block shifts, a probability law mu_c on sets of ordered type pairs.
The script checks, with Fractions only:

  1. the profile beats the threshold (4 (w.v)^2 > 9 max_s v^T A_s v), and every shift budget
     of alpha = v / sqrt(max) is at most 1;
  2. every shift set P - Q lies in one residue class mod 4;
  3. each set in the support is a packing: the shift sets of its pairs are pairwise disjoint;
  4. each mu_c is a probability law and every ordered pair (P,Q) is covered with probability
     alpha_P alpha_Q = v_P v_Q / max (1/6 for the first profile);
  5. with the four classes independent, the overlap totals
        omega(P,Q,R,S) = 1/2 [ Pr(PQ and RS both present) + Pr(QP and SR both present) ]
     (omega = 0 when (P,Q) = (R,S)) vanish on every conflicting quadruple and satisfy
        omega(P,Q,R,S) = omega(P,R,Q,S)   for all 6^4 quadruples of types.
"""

import json
from fractions import Fraction as Fr
from itertools import product
from math import prod
from pathlib import Path

TYPES = ((0, 4), (1, 5), (2,), (3,), (6,), (7,))
NAMES = ["".join(map(str, t)) for t in TYPES]
DELETION = [Fr(x, 100) for x in (55, 62, 30, 53, 62, 64, 28, 46)]   # host of the accepted notes
T = len(TYPES)
PAIRS = [(p, q) for p in range(T) for q in range(T)]
SHIFT = {(p, q): frozenset(a - b for a in TYPES[p] for b in TYPES[q]) for p, q in PAIRS}


def main():
    certs = json.loads(Path(__file__).with_name("certificate.json").read_text())
    assert [c["direction"] for c in certs] == [[1] * 6, [18, 17, 19, 13, 20, 15]]
    for cert in certs:
        check(cert)


def check(cert):
    v = cert["direction"]
    assert cert["partition"] == "|".join(NAMES) and len(v) == T and min(v) > 0
    print("profile direction", tuple(v))

    # 1. accepted profile and budgets
    w = [1 - prod(DELETION[b] for b in t) for t in TYPES]
    budget = {s: sum(v[p] * v[q] for p, q in PAIRS if s in SHIFT[(p, q)]) for s in range(-7, 8)}
    cap = max(budget.values())
    objective = sum(x * y for x, y in zip(w, v))
    assert 4 * objective**2 > 9 * cap
    marginal = {pq: Fr(v[pq[0]] * v[pq[1]], cap) for pq in PAIRS}
    assert all(Fr(b, cap) <= 1 for b in budget.values())
    print("  budgets v^T A_s v, s=0..7:", [budget[s] for s in range(8)],
          " (w.v)^2 / max =", objective**2 / cap, "=", float(objective**2 / cap), "> 9/4")

    # 2. residue classes
    cls = {}
    for pq in PAIRS:
        residues = {s % 4 for s in SHIFT[pq]}
        assert len(residues) == 1
        cls[pq] = residues.pop()

    # 3, 4. the laws
    law = {}
    for c in range(4):
        rows = []
        for row in cert["classes"][str(c)]:
            weight = Fr(row["weight"])
            pairs = [tuple(NAMES.index(x) for x in item.split("-")) for item in row["pairs"]]
            assert weight > 0 and len(set(pairs)) == len(pairs)
            assert all(cls[pq] == c for pq in pairs)
            for i, pq in enumerate(pairs):
                for rs in pairs[i + 1:]:
                    assert not SHIFT[pq] & SHIFT[rs], "not a packing"
            rows.append((weight, frozenset(pairs)))
        assert sum(wt for wt, _ in rows) == 1
        law[c] = rows
    for pq in PAIRS:
        assert sum(wt for wt, I in law[cls[pq]] if pq in I) == marginal[pq]
    print("  laws:", {c: len(law[c]) for c in law}, "sets; all 36 pair marginals equal v_P v_Q / max;",
          "largest denominator", max(wt.denominator for c in law for wt, _ in law[c]))

    # 5. overlaps
    def co(pq, rs):
        if cls[pq] != cls[rs]:
            return marginal[pq] * marginal[rs]          # independent classes
        return sum(wt for wt, I in law[cls[pq]] if pq in I and rs in I)

    def omega(P, Q, R, S):
        if (P, Q) == (R, S):
            return Fr(0)
        return (co((P, Q), (R, S)) + co((Q, P), (S, R))) / 2

    conflicts = free = positive = 0
    for P, Q, R, S in product(range(T), repeat=4):
        left, right = omega(P, Q, R, S), omega(P, R, Q, S)
        conflict = any(a - b - c + d == 0 for a in TYPES[P] for b in TYPES[Q]
                       for c in TYPES[R] for d in TYPES[S])
        assert conflict == bool(SHIFT[(P, Q)] & SHIFT[(R, S)]) == bool(SHIFT[(P, R)] & SHIFT[(Q, S)])
        if conflict:
            conflicts += 1
            assert left == right == 0
        else:
            free += 1
            positive += left > 0
            assert left == right, (P, Q, R, S, left, right)
            # the remaining symmetries of x - y - z + t = 0
            assert left == omega(R, S, P, Q) == omega(Q, P, S, R) == omega(S, Q, R, P)
    print(f"  type quadruples: {conflicts} conflicting (omega = 0), {free} free "
          f"({positive} with omega > 0); crossed identity holds on all {T**4}")
    print("  VERDICT: the four-column constraint does not exclude the profile", tuple(v))


if __name__ == "__main__":
    main()
