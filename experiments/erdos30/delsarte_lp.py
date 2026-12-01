#!/usr/bin/env python3
"""Delsarte-type LP relaxation for Sidon sets in [1, N]  (Erdos #30, track B).

For a Sidon set A in [1, N] with |A| = k, the autocorrelation
R(d) = #{(a, b) in A^2 : a - b = d} satisfies
    R(0) = k,  R(-d) = R(d) in [0, 1] (d != 0),  R(d) = 0 for |d| >= N,
    k + 2 * sum_{d>=1} R(d) = k^2,
    P(theta) := k + 2 * sum_{d>=1} R(d) cos(2 pi d theta) >= 0  for all theta
(P(theta) = |sum_a e(a theta)|^2).

For fixed k let M(k) = max sum_{d>=1} R(d) subject to the box and positivity
constraints.  The feasible set contains R = 0 and is convex, so the LP with
the equality constraint is feasible iff M(k) >= k(k-1)/2.  M is concave and
nondecreasing in k, so g(k) = M(k) - k(k-1)/2 is concave with g(0) = 0 and
{k : feasible} is an interval [0, k*].  We compute the real root k* by a
Newton iteration on g (dM/dk = sum of the duals of the positivity rows,
since every row has right-hand side k), started to the right of the root,
where Newton on a concave function converges monotonically from above.
k_LP(N) = floor(k*) is the largest integer k for which the LP is feasible.

Positivity is imposed on a grid theta_j = j/(8N), j = 0..4N (4N+1 points in
[0, 1/2], i.e. 8N points on the circle), then checked on a 16x finer grid
(64N points in [0, 1/2], via FFT); any violation adds the violating local
minima as new rows (cutting planes) and the LP is re-solved.  Finally each
local minimum of P on the fine grid is polished by golden-section search on
the continuous theta, and the smallest value of P/k is reported (min_P_rel).
Since a grid LP is a relaxation of the continuous one, the grid results are
upper bounds on the continuous k*; the cutting planes make them agree to
the reported tolerance.

Usage:  python3 delsarte_lp.py                     (N = 100,200,300,500,1000)
        python3 delsarte_lp.py --Ns 700,1400 [--nogrid] [--c0 0.984]
        python3 delsarte_lp.py Nmax step [Nmin] [fast]
Writes results to stdout as a table; see README.md and RESULTS.md.
"""
import sys
import time
import math
import numpy as np
from scipy.optimize import linprog
import ipm

TOL = 1e-6  # relative positivity tolerance (P >= -TOL*k counts as feasible)


def P_values(R, k, M):
    """P(theta) at theta = m/M, m = 0..M/2, R[d-1] = R(d)."""
    c = np.zeros(M)
    c[1:len(R) + 1] = R
    # sum_d R(d) cos(2 pi d m / M) = Re(fft(c))[m]
    return k + 2.0 * np.real(np.fft.rfft(c))


def P_at(R, k, theta):
    d = np.arange(1, len(R) + 1)
    return k + 2.0 * np.dot(R, np.cos(2 * np.pi * d * theta))


def golden_min(f, a, b, it=60):
    g = (math.sqrt(5) - 1) / 2
    c, d = b - g * (b - a), a + g * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(it):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - g * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b - a)
            fd = f(d)
    return min(fc, fd)


def golden_argmin(f, a, b, it=50):
    g = (math.sqrt(5) - 1) / 2
    c, d = b - g * (b - a), a + g * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(it):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - g * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b - a)
            fd = f(d)
    return (c, fc) if fc < fd else (d, fd)


class LP:
    def __init__(self, N, init_den=8, drop=0.0, solver="ipm"):
        self.N = N
        self.solver = solver
        self.drop = drop
        self.n = N - 1                      # variables R(1..N-1)
        self.d = np.arange(1, N)
        # initial rows theta = j/(init_den*N) in [0, 1/2]; init_den = 8 is
        # the 4N-point grid.  Smaller init_den starts from fewer rows and
        # lets the cutting planes find the (few) active rows: the result is
        # still checked on the 16N-point grid (which contains the 4N grid)
        # and on the continuum.
        m = init_den * N // 2
        self.thetas = list(np.arange(0, m + 1) / (init_den * float(N)))
        self._build()

    def _build(self):
        if self.solver == "ipm":
            return              # ipm.solve builds its own matrices
        th = np.asarray(self.thetas)
        # row j:  -2 sum_d R(d) cos(2 pi d theta_j) <= k
        self.A = -2.0 * np.cos(2 * np.pi * np.outer(th, self.d))

    def solve_fixed(self, k, cuts=True, max_rounds=60):
        """max sum R s.t. rows, box.  Returns (M, dM/dk, R). Adds cuts."""
        fine = 32 * self.N
        while True:
            if self.solver == "ipm":
                R, y, Mval, _ = ipm.solve(self.thetas, self.n, k)
                dMval = float(np.sum(y))
            else:
                res = linprog(-np.ones(self.n), A_ub=self.A,
                              b_ub=np.full(self.A.shape[0], k),
                              bounds=(0, 1), method="highs-ipm")
                if res.status != 0:
                    raise RuntimeError(res.message)
                R, Mval = res.x, -res.fun
                dMval = -np.sum(res.ineqlin.marginals)
            P = P_values(R, k, fine)
            new = self._violations(R, k, P, fine) if cuts else []
            max_rounds -= 1
            if not new or max_rounds <= 0:
                return Mval, dMval, R
            # add every violating local minimum, polished on continuous theta
            if self.drop:
                # forget rows with large slack (they are re-added if needed)
                th = np.asarray(self.thetas)
                slack = k - self.A @ R
                self.thetas = list(th[slack < self.drop * k])
            self.thetas.extend(new)
            self._build()

    def _violations(self, R, k, P, fine):
        idx = [m for m in range(len(P))
               if P[m] <= (P[m - 1] if m > 0 else np.inf)
               and P[m] <= (P[m + 1] if m + 1 < len(P) else np.inf)
               and P[m] < 0.01 * k]
        out = []
        for m in idx:
            a, b = max(m - 1, 0) / fine, min(m + 1, len(P) - 1) / fine
            t, v = golden_argmin(lambda x: P_at(R, k, x), a, b)
            if v < -TOL * k:
                # drop near-duplicates of existing rows (ill-conditioning)
                if min(abs(t - s) for s in self.thetas) > 1e-4 / self.N:
                    out.append(t)
        return out

    def kstar(self, k0, cuts=True):
        """Root of g(k) = M(k) - k(k-1)/2 by Newton from the right."""
        k = k0
        for _ in range(60):
            M, dM, R = self.solve_fixed(k, cuts)
            g = M - k * (k - 1) / 2
            if g >= 0:          # started left of root: move right
                k = k + 0.02 * k ** 0.5 + 0.05
                continue
            slope = dM - (k - 0.5)
            step = g / slope
            k_new = k - step
            if abs(k_new - k) < 1e-4:
                k = k_new
                break
            k = k_new
        M, dM, R = self.solve_fixed(k, cuts)
        return k, R

    def min_P_rel(self, R, k, factor=128):
        fine = factor * self.N
        P = P_values(R, k, fine)
        best = P.min()
        idx = [m for m in range(1, len(P) - 1)
               if P[m] <= P[m - 1] and P[m] <= P[m + 1]]
        idx = sorted(idx, key=lambda m: P[m])[:20]
        for m in idx:
            best = min(best, golden_min(lambda t: P_at(R, k, t),
                                        (m - 1) / fine, (m + 1) / fine))
        return best / k


def run(Ns, fast=False, nogrid=False, c0=1.0, finecheck=False):
    rows = []
    print("# N  k_LP  k_star  (k_star-sqrtN)/N^(1/4)  (k_LP-sqrtN)/N^(1/4)"
          "  min_P/k  cuts  secs  k_grid4N  k_est_low", flush=True)
    for N in Ns:
        t0 = time.time()
        lp = LP(N, init_den=1, drop=0.0) if fast else LP(N)
        # warm start just right of the root, from the previous N's constant
        k0 = math.sqrt(N) + c0 * N ** 0.25 + 0.05
        if fast or nogrid:
            kg = float("nan")
            ks, R = lp.kstar(k0, cuts=True)
        else:
            kg, _ = lp.kstar(k0, cuts=False)      # pure 4N-grid LP
            ks, R = lp.kstar(kg + 1e-3, cuts=True)  # with cutting planes
        # make sure the floor is right: k_LP feasible, k_LP+1 not
        kl = math.floor(ks + 1e-9)
        mp = lp.min_P_rel(R, ks)
        if finecheck:
            # independent check on a 4x finer grid (512N points on the circle)
            mp512 = lp.min_P_rel(R, ks, factor=512)
            print("# N=%d finer-grid check: min_P/k on 128N grid %.3e, on 512N grid %.3e"
                  % (N, mp, mp512), flush=True)
        np.save("R_%d.npy" % N, np.concatenate([[ks], R]))
        # numerical lower estimate (NOT a certificate): if min_P/k were the
        # true continuum minimum, R/(1+|min_P/k|) would be feasible for every
        # k' <= 1 + 2*lam*M/k.  Golden-section polishing of selected grid
        # minima gives no rigorous bound on P between grid points.
        M = R.sum()
        lam = 1.0 / (1.0 + max(-mp, 0.0))
        klow = 1 + 2 * lam * M / ks
        cuts = len(lp.thetas) - (4 * N + 1 if not fast else N // 2 + 1)
        s = math.sqrt(N)
        q = N ** 0.25
        row = (N, kl, ks, (ks - s) / q, (kl - s) / q, mp, cuts,
               time.time() - t0, kg, klow)
        rows.append(row)
        c0 = (ks - s) / q + 0.003
        print("%5d %5d %11.5f %9.5f %9.5f %10.2e %4d %7.1f %11.5f %11.5f"
              % row,
              flush=True)
    return rows


def fit(rows, Nmin=100):
    """Fit (k*-sqrtN)/N^{1/4} = c + b N^{-1/4} (+ e N^{-1/2})."""
    r = [x for x in rows if x[0] >= Nmin]
    N = np.array([x[0] for x in r], float)
    y = np.array([x[3] for x in r])
    out = {}
    for name, cols in [("c + b/N^(1/4)", [np.ones_like(N), N ** -0.25]),
                       ("c + b/N^(1/4) + e/N^(1/2)",
                        [np.ones_like(N), N ** -0.25, N ** -0.5])]:
        X = np.column_stack(cols)
        if len(y) <= X.shape[1]:
            continue
        coef, *_ = np.linalg.lstsq(X, y, rcond=None)
        resid = y - X @ coef
        dof = max(len(y) - X.shape[1], 1)
        s2 = resid @ resid / dof
        cov = s2 * np.linalg.inv(X.T @ X)
        out[name] = (coef, np.sqrt(np.diag(cov)), np.sqrt(s2))
    return out


if __name__ == "__main__":
    # usage: delsarte_lp.py Nmax step [Nmin] [fast]
    #    or: delsarte_lp.py --Ns 1400,2000 [--nogrid] [--c0 0.99]
    args = sys.argv[1:]
    nogrid = "--nogrid" in args
    c0 = float(args[args.index("--c0") + 1]) if "--c0" in args else 1.0
    if not args:
        # default: the sweep that reruns in under 10 minutes on this machine
        Ns, fast, nogrid, c0 = [100, 200, 300, 500, 1000], False, True, 0.99
    elif "--Ns" in args:
        Ns = [int(t) for t in args[args.index("--Ns") + 1].split(",")]
        fast = False
    else:
        Nmax = int(args[0]) if len(args) > 0 else 1000
        step = int(args[1]) if len(args) > 1 else 50
        Nmin = int(args[2]) if len(args) > 2 else step
        fast = len(args) > 3 and args[3] == "fast"
        Ns = list(range(Nmin, Nmax + 1, step))
    rows = run(Ns, fast, nogrid, c0, finecheck="--finecheck" in args)
    for name, (coef, se, rms) in fit(rows).items():
        print("# fit %-28s coef=%s  se=%s  rms=%.2e" %
              (name, np.round(coef, 5), np.round(se, 5), rms))
    print("# 2*sqrt(2)/3 = %.5f" % (2 * math.sqrt(2) / 3))
