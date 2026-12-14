#!/usr/bin/env python3
"""Independent numerical reproduction of the Delsarte-type LP values k*(N) (Erdős #30).

Written from README.md, "The relaxation"; it does not import delsarte_lp.py or ipm.py and uses
scipy.optimize.linprog(method="highs") instead of the author's interior-point code.

For a Sidon set A ⊆ [1, N] with |A| = k and R(d) = #{(a, b) ∈ A² : a − b = d}:
R(0) = k, R(−d) = R(d) ∈ [0, 1], R(d) = 0 for |d| ≥ N, k + 2 Σ_{d≥1} R(d) = k², and
P(θ) = k + 2 Σ_{d=1}^{N−1} R(d) cos(2π d θ) ≥ 0 for every θ.

M(k) = max Σ_{d≥1} R(d) over R ∈ [0, 1]^{N−1} with P ≥ 0.  The feasible set contains R = 0 and
is convex, so the LP with the equality is feasible iff M(k) ≥ k(k − 1)/2.  M is concave in k
(the optimum of a maximisation LP is concave in its right-hand side), so g(k) = M(k) − k(k−1)/2
is concave and its largest root k* is found by Newton's method started to the right of the root;
then every Newton iterate stays to the right of k*.  dM/dk is the sum of the duals of the
positivity rows (k is the right-hand side of each of them).

Positivity is imposed on θ_j = j/(8N), j = 0..4N, plus cutting planes.  After each solve P is
evaluated on the 64N-point circle grid θ = j/(64N) (by FFT).  Every local minimum of that grid is
polished on the continuous circle (vectorised golden-section search in its two grid cells, then
Newton steps on P′), and every polished minimum with P < −10⁻⁷·k is added as a row; the LP is
re-solved until none is left.  Polishing matters: cuts placed only at grid points leave dips of
order 10⁻³·k between grid points at N = 150 and move k* by about 10⁻³ (see REPRODUCE.md).
Cuts are kept across k, since P ≥ 0 must hold at every θ for every k.

At k* the script prints two checks of P/k: the minimum over the 64N-point grid, and the minimum
over the polished local minima (a numerical estimate of the continuum minimum, not a bound).
`--finecheck` also prints the minimum of P/k on a 16× finer 1024N-point grid.
This is a numerical reproduction, not a certificate.
"""
import argparse
import math
import sys
import time

import numpy as np
import scipy
from scipy.optimize import linprog

RESULTS_MD = {50: 9.65435, 100: 13.10768, 150: 15.69679}
CUT_TOL = 1e-7          # add a cut where the polished P < −CUT_TOL·k
GOLD = (math.sqrt(5) - 1) / 2


class DelsarteLP:
    def __init__(self, N):
        self.N = N
        self.d = np.arange(1, N, dtype=float)
        self.thetas = [j / (8 * N) for j in range(4 * N + 1)]
        self.rows = [self._row(t) for t in self.thetas]

    def _row(self, t):
        # -2 Σ R(d) cos(2π d θ) <= k   <=>   P(θ) >= 0
        return -2.0 * np.cos(2 * math.pi * self.d * t)

    def P_grid(self, R, k, mult=64):
        """P(j/L) for j = 0..L/2, L = mult·N (P is even, so the half circle suffices)"""
        L = mult * self.N
        a = np.zeros(L)
        a[1:self.N] = R
        return k + 2.0 * np.fft.rfft(a).real, L

    def P_at(self, R, k, t):
        return k + 2.0 * np.cos(2 * math.pi * np.outer(t, self.d)) @ R

    def polish(self, R, k, t0, h):
        """local minima of P near the grid minima t0, searched in [t0 − h, t0 + h]"""
        a, b = t0 - h, t0 + h
        c, e = b - GOLD * (b - a), a + GOLD * (b - a)
        fc, fe = self.P_at(R, k, c), self.P_at(R, k, e)
        for _ in range(40):                    # bracket shrinks to 2h·0.618⁴⁰ ≈ 10⁻⁸·h
            left = fc < fe
            b = np.where(left, e, b)
            a = np.where(left, a, c)
            c_new = np.where(left, b - GOLD * (b - a), e)
            e_new = np.where(left, c, a + GOLD * (b - a))
            c, e = c_new, e_new
            fc, fe = self.P_at(R, k, c), self.P_at(R, k, e)
        t = (a + b) / 2
        w = 2 * math.pi * self.d
        for _ in range(3):                     # Newton on P′, kept inside the bracket
            arg = np.outer(t, w)
            d1 = -2.0 * np.sin(arg) @ (R * w)
            d2 = -2.0 * np.cos(arg) @ (R * w * w)
            step = np.where(d2 > 0, d1 / np.where(d2 > 0, d2, 1.0), 0.0)
            t = np.clip(t - step, t0 - h, t0 + h)
        return t, self.P_at(R, k, t)

    def check(self, R, k):
        """(grid min of P, polished θ and P at every grid local minimum)"""
        P, L = self.P_grid(R, k)
        Pm = np.concatenate(([P[1]], P, [P[-2]]))
        loc = np.where((P <= Pm[:-2]) & (P <= Pm[2:]))[0]
        t, Pt = self.polish(R, k, loc / L, 1.0 / L)
        return float(P.min()), t, Pt

    def solve_fixed(self, k):
        """M(k), dM/dk, R and the two checks, with cutting planes until no polished violation"""
        n = self.N - 1
        for _ in range(200):
            A = np.array(self.rows)
            res = linprog(-np.ones(n), A_ub=A, b_ub=np.full(len(self.rows), float(k)),
                          bounds=[(0.0, 1.0)] * n, method="highs")
            if res.status != 0:
                raise RuntimeError("HiGHS status %d: %s" % (res.status, res.message))
            R = res.x
            Pmin, t, Pt = self.check(R, k)
            bad = Pt < -CUT_TOL * k
            if not bad.any():
                M = -res.fun
                dM = -float(np.sum(res.ineqlin.marginals))
                return M, dM, R, Pmin / k, float(Pt.min()) / k
            for th in t[bad]:
                self.thetas.append(float(th))
                self.rows.append(self._row(th))
        raise RuntimeError("cutting planes did not converge at k = %r" % k)


def kstar(N, log):
    lp = DelsarteLP(N)
    k = math.sqrt(N) + 2 * N ** 0.25 + 1.0      # to the right of the root (g < 0 is checked)
    it = 0
    while True:
        it += 1
        M, dM, R, gridmin, polmin = lp.solve_fixed(k)
        g = M - k * (k - 1) / 2
        dg = dM - (k - 0.5)
        log("  N %d it %d k %.9f M %.9f g %.3e dg %.5f rows %d" % (N, it, k, M, g, dg, len(lp.rows)))
        if it == 1 and g >= 0:
            k += 2.0      # not right of the root yet
            it = 0
            continue
        if abs(g) < 1e-9:
            return k, gridmin, polmin, it, len(lp.rows) - (4 * N + 1), lp, R
        if dg >= 0:
            raise RuntimeError("derivative not negative at k = %r" % k)
        k_new = k - g / dg
        if abs(k_new - k) < 1e-10:
            return k_new, gridmin, polmin, it, len(lp.rows) - (4 * N + 1), lp, R
        k = k_new
        if it > 60:
            raise RuntimeError("Newton did not converge")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--verbose", action="store_true", help="print every Newton step")
    ap.add_argument("--finecheck", action="store_true",
                    help="also print min P/k on a 16x finer 1024N-point grid at k*")
    args = ap.parse_args()
    log = print if args.verbose else (lambda *a: None)
    print("scipy %s, numpy %s, Python %s" % (scipy.__version__, np.__version__, sys.version.split()[0]))
    print("%5s %6s %11s %11s %10s %14s %14s %5s %5s %6s" % (
        "N", "floor", "k*", "RESULTS.md", "diff", "minP/k 64N", "minP/k polish", "newt", "cuts", "sec"))
    ok_all = True
    t0 = time.time()
    for N in (50, 100, 150):
        t1 = time.time()
        k, gridmin, polmin, it, cuts, lp, R = kstar(N, log)
        ref = RESULTS_MD[N]
        ok = (math.floor(k) == math.floor(ref) and abs(k - ref) < 5e-4
              and gridmin >= -1e-6 and polmin >= -1e-6)
        ok_all &= ok
        print("%5d %6d %11.6f %11.5f %10.2e %14.3e %14.3e %5d %5d %6.1f %s" % (
            N, math.floor(k), k, ref, k - ref, gridmin, polmin, it, cuts, time.time() - t1,
            "ok" if ok else "FAIL"), flush=True)
        if args.finecheck:
            P, L = lp.P_grid(R, k, mult=1024)
            print("      N %d: min P/k on the %d-point grid = %.3e" % (N, L, P.min() / k), flush=True)
    print("total %.1f s; %s" % (time.time() - t0,
                                "every row: same floor, |k* - RESULTS.md| < 5e-4, min P/k >= -1e-6"
                                if ok_all else "SOME ROW FAILED"))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
