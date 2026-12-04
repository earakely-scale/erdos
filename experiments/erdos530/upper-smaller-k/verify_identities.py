"""Exact end-to-end tests of (1), (2) and (3) of NOTES.md on concrete Sidon sets.

These are sanity tests on small hosts, not proofs.  For random Sidon seeds S in
[M] and both certificate rows (the real kernels, cut interval and shares):

* (2): the expected score F_x is computed by splitting the cut interval at
  every point location and enumerating both coin outcomes, and compared with
  the closed formula for Z_t(y);
* (1): sum_{x in B} F_x <= |B|(|B|-1) + Q for B inside the exceptional set
  E = {x not in S : R_S(x) < r tau m} (on these hosts r tau m < 1, so
  R_S(x) = 0 and the term r g_* tau m is not needed);
* (3): 2Q/(tau^2 M) <= R L - E_W(nu) + k W(0)/(tau^2 M), with E_W(nu) summed
  over all ordered pairs of S.

    python3 -B experiments/erdos530/upper-smaller-k/verify_identities.py
"""

import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_independent as V  # noqa: E402


def run(R, rng, trials):
    row = V.Row(R)
    b = row.b
    tau = Fr(1, R)
    done = 0
    for _ in range(trials):
        M = rng.choice([150, 260, 400, 700, 1000])
        keep = rng.choice([0.08, 0.15, 0.3, 0.6])
        S, sums = [], set()
        for a in rng.sample(range(1, M + 1), M):
            new = {a + c for c in S} | {2 * a}
            if not (new & sums) and rng.random() < keep:
                S.append(a)
                sums |= new
            if len(S) * len(S) >= M:        # keep k <= m
                break
        S.sort()
        Sset = set(S)
        k = len(S)

        def u(a):
            return Fr(R * (2 * a - 1), 2 * M)

        def C(v):
            return min(Fr(1), max(Fr(0), (v - b) / Fr(R - 2 * b)))

        memo = {}

        def gp(d):
            if (1, abs(d)) not in memo:
                memo[1, abs(d)] = V.g(row.w(row.fwd, V.SHARE_F, Fr(R * abs(d), M)))
            return memo[1, abs(d)]

        def gm(d):
            if (0, abs(d)) not in memo:
                memo[0, abs(d)] = V.g(row.w(row.rev, V.SHARE_R, Fr(R * abs(d), M)))
            return memo[0, abs(d)]

        D = {a - c for a in S for c in S if a > c}
        assert len(D) == k * (k - 1) // 2
        # exceptional points: m*m = M, r tau m < 1 here, so R_S(x) = 0
        assert V.r_CUT * V.r_CUT * tau * tau * M < 1
        pair = {}
        for a in S:
            for c in S:
                pair.setdefault(a - c, 0)
                pair[a - c] += 1
        E = [x for x in range(1, M + 1) if x not in Sset
             and not any((x - a) in pair for a in S)]   # a + (b - c) = x
        if len(E) < 2:
            continue
        B = rng.sample(E, min(len(E), rng.randrange(2, 9)))

        def W(d):
            v = Fr(R * abs(d), M)
            return row.w(row.fwd, V.SHARE_F, v) + row.w(row.rev, V.SHARE_R, v)

        Q = sum(W(d) for d in range(1, M) if d not in D)
        # (3)
        energy = sum(W(a - c) for a in S for c in S) / (tau * tau * M)
        assert 2 * Q / (tau * tau * M) <= R * row.L_int - energy + k * W(0) / (tau * tau * M)
        # F_x two ways
        total = Fr(0)
        for x in B:
            t = u(x)
            formula = Fr(0)
            for a in S:
                y = u(a)
                if y > t:
                    formula += (1 - (C(t) + C(y)) / 2) * gp(a - x) + C(t) * gm(a - x)
                else:
                    formula += ((C(t) + C(y)) / 2) * gp(a - x) + (1 - C(t)) * gm(a - x)
            # direct: split [b, R-b] at the locations of x and the seed
            cuts = sorted({Fr(b), Fr(R - b)} | {v for v in [t] + [u(a) for a in S]
                                                if b < v < R - b})
            direct = Fr(0)
            for lo, hi in zip(cuts, cuts[1:]):
                mid = (lo + hi) / 2
                prob = (hi - lo) / (R - 2 * b)
                x_left = t < mid
                eps = 1 if x_left else -1
                for chosen_left in (True, False):
                    for a in S:
                        a_left = u(a) < mid
                        if x_left == chosen_left or a_left == x_left:
                            d = eps * (a - x)
                            direct += prob / 2 * (gp(d) if d > 0 else gm(d))
            assert direct == formula, (R, M, x)
            total += formula
        # (1): here R_S(x) = 0 on B, so no displacement of B lies in +-D and the
        # proof gives the inequality even without the term r g_* tau m.
        assert total <= len(B) * (len(B) - 1) + Q, (R, M, S, B)
        done += 1
    print(f"R={R}: (1), (2), (3) hold exactly on {done} random Sidon seeds")


if __name__ == "__main__":
    rng = random.Random(5302)
    for R in (100, 135):
        run(R, rng, 150)
    print("verify_identities: all checks passed")
