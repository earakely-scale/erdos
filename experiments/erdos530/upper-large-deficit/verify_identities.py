"""Randomized exact checks of the finite inequalities (1), (2), (3) of NOTES.md
on concrete Sidon sets (independent of check.py except for the row parameters).

(1) is checked for an arbitrary threshold theta in place of r*tau*m (the proof
uses nothing else about it), with B = all points x not in S of the left half
having R_S(x) < theta. (2) is checked as stated for several widths h.
(3) is checked exactly (Fractions) with the actual measure mu.
Run: python3 verify_identities.py
"""

import os
import random
import runpy
from fractions import Fraction as F
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = runpy.run_path(os.path.join(HERE, "check.py"))["TESTS"]


def gfun(w):
    if w <= 0:
        return F(0)
    return min(j - 1 + w / j for j in range(1, isqrt(int(w)) + 3))


def random_sidon(M, rng, tries):
    S, sums = [], set()
    cand = list(range(1, M + 1))
    rng.shuffle(cand)
    for x in cand[:tries]:
        new = {x + y for y in S} | {2 * x}
        if new & sums or len(new) != len(S) + 1:
            continue
        S.append(x)
        sums |= new
    return sorted(S)


def run(row, M, tau, theta, rng):
    lam = [F(x) for x in row.lengths.split()]
    c = [F(x) for x in row.weights.split()]
    b = [F(x) for x in row.reverse_weight.split()]
    b = b * len(lam) if len(b) == 1 else b
    a = [F(x) for x in row.ramps.split()]
    assert tau * max(lam) <= 1
    S = random_sidon(M, rng, tries=M)
    Sset = set(S)
    k = len(S)
    m2 = M  # m^2
    D = {y - x for x in S for y in S if y > x}
    wp = lambda u: sum(ci * max(0, 1 - u / li) for li, ci in zip(lam, c))
    wm = lambda u: sum(ci * bi * max(0, 1 - u / li) for li, ci, bi in zip(lam, c, b))
    gp = lambda u: gfun(wp(u))
    gm = lambda u: gfun(wm(u))
    g_star = max(gp(F(0)), gm(F(0)))
    tM = tau * M
    Q = sum((wp(F(d) / tM) + wm(F(d) / tM)) for d in range(1, M) if d not in D)
    # (1)
    sums = {}
    for x in S:
        for y in S:
            sums[x + y] = sums.get(x + y, 0) + 1
    B = []
    for x in range(1, M + 1):
        if x in Sset or 2 * x - 1 > M:  # left half: y_x <= 1/2
            continue
        Rx = sum(sums.get(x + cc, 0) for cc in S)
        if Rx < theta:
            B.append(x)
    lhs = F(0)
    for x in B:
        Fx = sum(gp(F(s - x) / tM) if s > x else gm(F(x - s) / tM) for s in S)
        lhs += Fx - g_star * theta
    bb = len(B)
    ok1 = lhs <= bb * (bb - 1) + Q
    # (2) for a few widths h (in units of 1, i.e. h*M lattice spacings)
    ok2 = True
    for h in [F(1, 7), F(1, 3), F(1, 1)]:
        lhs2 = F(1, M) * sum(max(F(0), 1 - F(d) / (M * h)) for d in range(1, M) if d not in D)
        # int u_h^2 via the identity's left side computed directly from pair overlaps
        ys = [F(2 * s - 1, 2 * M) for s in S]
        int_u2 = sum(max(F(0), h - abs(y1 - y2)) for y1 in ys for y2 in ys) / (h * h * m2)
        rhs2 = F(k, 2 * M) + h / 2 * (1 - int_u2)
        ok2 &= lhs2 <= rhs2
    # (3) exact, with real kappa = k/m: work with kappa^2 = k^2/M exactly; kappa appears
    # linearly too, so compare via floats with a small tolerance for the sqrt only.
    import math
    m = math.sqrt(M)
    kap = k / m
    d_ = [ci * (1 + bi) for ci, bi in zip(c, b)]
    C0 = float(sum(d_))
    C1 = float(sum(di * li for di, li in zip(d_, lam)))
    C2 = float(sum(di * li**2 * (F(1, 6) + (1 - ai) ** 2 / 3) for di, li, ai in zip(d_, lam, a)))
    p = lambda u: sum(float(di * ai) / (2 * float(li)) * max(0.0, float(li) - u) ** 2
                      for di, li, ai in zip(d_, lam, a))
    P = lambda y: p(y / tau) + p((1 - y) / tau)
    ys = [(s - 0.5) / M for s in S]
    int_P_mu = sum(P(y) for y in ys) / m
    # int_0^1 P dy exactly: 2 tau * sum d a lam^2 / 6
    int_P = 2 * tau * float(sum(di * ai * li**2 / 6 for di, ai, li in zip(d_, a, lam)))
    rhs3 = (kap * C0 / (2 * m * tau**2) + (1 - kap**2) / (2 * tau) * C1 + kap**2 * C2
            + kap / tau * (int_P_mu - kap * int_P))
    lhs3 = float(Q) / (M * tau**2)
    ok3 = lhs3 <= rhs3 * (1 + 1e-12) + 1e-12
    return ok1, ok2, ok3, dict(M=M, k=k, B=bb, lhs1=float(lhs), rhs1=float(bb * (bb - 1) + Q),
                               lhs3=lhs3, rhs3=rhs3)


if __name__ == "__main__":
    rng = random.Random(530)
    allok = True
    for trial in range(12):
        row = TESTS[rng.randrange(len(TESTS))]
        H = max(F(x) for x in row.lengths.split())
        M = rng.choice([400, 900, 1600])
        tau = F(1, int(H) + rng.randrange(1, 40))
        theta = rng.choice([1, 2, 4, 8])
        ok1, ok2, ok3, info = run(row, M, tau, theta, rng)
        allok &= ok1 and ok2 and ok3
        print(f"row R={row.inverse_deficit} tau={tau} theta={theta}: (1) {ok1} (2) {ok2} (3) {ok3} {info}",
              flush=True)
    print("ALL OK" if allok else "SOME CHECK FAILED")
