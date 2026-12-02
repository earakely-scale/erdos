#!/usr/bin/env python3
"""Re-optimised constants for Phal-Gemini's proof of ell(N) < (1-delta')sqrt(N).

Every real quantity is an mpmath interval (mpmath.iv), so each printed
inequality is checked rigorously: a check passes only if it holds for the
whole interval.  Polynomial inequalities in delta are checked in exact
rational arithmetic (fractions.Fraction).  See NOTES.md for the lemmas.

Usage:  python3 constants.py            (prints the derivation and checks)
        python3 constants.py --scan     (also scans lambda, informational)
"""
import sys
from fractions import Fraction as Fr
from mpmath import iv, mp

iv.dps = 60
mp.dps = 60

def I(x):
    return iv.mpf(x) if not isinstance(x, Fr) else iv.mpf(x.numerator) / x.denominator

def hi(x):
    return mp.make_mpf(x._mpi_[1])

def check(name, cond):
    # cond is an interval comparison result: True only if it holds on the whole interval
    ok = bool(cond)
    print(("  [ok]   " if ok else "  [FAIL] ") + name)
    if not ok:
        raise SystemExit("check failed: " + name)

# ---------------- free parameters (all rational) ----------------
LAM   = Fr(1010)        # lambda = eta/tau            (paper: 3600)
RHO   = Fr(1, 1000)     # rho = h0/(tau M)            (paper: 1)
E0    = Fr(1, 10**4)    # eps0/eta                    (paper: 1/200)
NU    = Fr(1, 10**6)    # slack absorbing all lower-order terms (conditions T1-T6)
GAM   = Fr(1, 256)      # margin: c = 1 - GAM*delta   (paper: 1/16)
THETA = Fr(1, 2) + 2 * GAM   # tau = THETA*delta      (paper: 5/8)
BETA  = Fr(1, 256)      # deletion tail slack: |D| > (1-BETA) delta n (paper: 1/16)
EET   = Fr(1, 256)      # Erdos-Turan error: 2M^{1/4} <= EET delta sqrt(M) (paper: 1/32)
U1    = Fr(1, 4)        # Case 1 / Case 2 threshold (paper: 1/4)

def bad_set_constant(lam, rho=RHO, e0=E0, nu=NU, verbose=False):
    """Upper bound for b_L/(eta sqrt M) from Lemmas U, MD, BS of NOTES.md."""
    lam, rho, e0, nu = I(lam), I(rho), I(e0), I(nu)
    cu = iv.sqrt(2 + rho) * (1 + nu)                       # Lemma U
    sl = iv.sqrt(lam)
    xi = rho / lam + (1 + 2 * nu) * (I(8) / 15 * cu / sl + cu * iv.sqrt(rho) / lam)
    W = I(1) / 6 + xi + 1 / lam + 2 * nu                     # Lemma MD
    L = I(1) / 2 - rho / lam - I(2) / 3 * cu / sl - e0 - 2 * nu   # Lemma BS, lower bound
    diag = I(1) / 2 + rho / lam + I(2) / 3 * cu / sl * (1 + rho / lam * (1 + 2 * nu)) ** 1.5
    gapCS = L * L - W
    if verbose:
        print("  c_u   =", cu)
        print("  xi    =", xi)
        print("  W     =", W, "  (paper: 1/5)")
        print("  L     =", L, "  (paper: 23/50)")
        print("  diag  =", diag, "  (paper: 21/20)")
        print("  L^2-W =", gapCS, "  (paper: 29/2500)")
    return W, L, diag, gapCS

def main():
    scan = "--scan" in sys.argv
    if scan:
        print("lambda scan of 2*lambda*b_L (floats from interval midpoints):")
        best = None
        for lam in list(range(400, 3001, 10)):
            W, L, diag, g = bad_set_constant(Fr(lam))
            if not bool(g > 0):
                continue
            v = 2 * lam * (W * diag / g)
            m = float(hi(v))
            if best is None or m < best[0]:
                best = (m, lam)
        print("  best lambda", best[1], " 2*lambda*b_L <=", best[0])

    print("Parameters: lambda=%s rho=%s eps0/eta=%s nu=%s gamma=%s theta=%s beta=%s eps_ET=%s"
          % (LAM, RHO, E0, NU, GAM, THETA, BETA, EET))
    print("Bad-set lemma constants (units of eta*sqrt(M)):")
    W, L, diag, g = bad_set_constant(LAM, verbose=True)
    check("L > 0 and L^2 - W > 0", (L > 0) and (g > 0))
    bL = W * diag / g
    print("  b_L  <=", bL, "  (paper: 525/29 = 18.10)")
    Kiv = 2 * I(LAM) * I(THETA) * bL
    # round K up to a rational (we only need an upper bound)
    K = Fr(int(mp.ceil(hi(Kiv) * 1000)), 1000)
    check("2*lambda*theta*b_L <= K = %s" % K, Kiv <= I(K))
    print("  container slack K =", K, "  (paper: 84000)")

    gap = 1 - BETA - THETA - EET
    print("Single-container step: gap = 1 - beta - theta - eps_ET =", gap, "=", float(gap), " (paper: 9/32)")
    check("gap > 0", gap > 0)
    eps = gap / K
    print("  eps = gap/K =", float(eps), " (paper: 1/(4K) = 1/336000)")
    epsI = I(eps)
    H = -epsI * iv.log(epsI) - (1 - epsI) * iv.log(1 - epsI)
    # need ln 4 + H(eps) + eps*ln(delta) <= -delta, delta = 2^-X
    Xreal = (iv.log(4) + H) / (epsI * iv.log(2))
    X = int(mp.ceil(hi(Xreal))) + 1
    delta = Fr(1, 2 ** X)
    lhs = iv.log(4) + H - epsI * X * iv.log(2) + I(1) / 2 ** X
    check("ln4 + H(eps) + eps ln(delta) + delta <= 0 with delta = 2^-%d" % X, lhs <= 0)
    print("  delta = 2^-%d   (paper: 2^-1050000)" % X)
    print("  margin delta' = gamma*delta = 2^-%d   (paper: 2^-1050004)" % (X + 8))

    # polynomial checks, exact
    d = delta
    check("theta < 5/8 (Case 1 with tail gamma1 = delta/8)",
          (1 - Fr(7, 8) * d) * (1 + U1 * d) < 1 - THETA * d)
    check("Case 2 threshold: (1-(1-beta)delta)(1+u1 delta) >= ... u1 - eps_ET >= 1/5", U1 - EET >= Fr(1, 5))
    P = (1 - GAM * d) ** 2 * (1 - d - d * d) - (1 - THETA * d) ** 2
    check("Step 1 of main proof: (1-gamma d)^2(1-d-d^2) - (1-theta d)^2 > 0 (exact)", P > 0)
    check("eps < 1/2 and delta < eps/(1-eps)", eps < Fr(1, 2) and d < eps / (1 - eps))

    # ---------------- N0 ----------------
    print("Threshold N0 (log2 values; every condition is monotone in M):")
    tau = THETA * d
    eta = LAM * tau
    eps0 = E0 * eta
    lg = lambda x: iv.log(I(x)) / iv.log(2)
    conds = {}
    # T1: rho*tau*M >= 1/nu ; T2: sqrt M >= 1/(nu*rho*tau^2) ; T3: sqrt M <= nu eta^2 M
    # T4: 1/M <= nu*eta ; T6: 2 M^{1/4} <= EET*delta*sqrt M
    conds["T1 rho tau M >= 1/nu"] = lg(1 / (NU * RHO * tau))
    conds["T2 sqrt M >= 1/(nu rho tau^2)"] = 2 * lg(1 / (NU * RHO * tau * tau))
    conds["T3 sqrt M >= 1/(nu eta^2)"] = 2 * lg(1 / (NU * eta * eta))
    conds["T4 M >= 1/(nu eta)"] = lg(1 / (NU * eta))
    conds["T6 M^{1/4} >= 2/(eps_ET delta)"] = 4 * lg(2 / (EET * d))
    conds["Bad1 delta^3 N >= 64"] = lg(64 / d ** 3) + 1
    # main: delta^2 sqrt M / 2^18 >= 8 (324/eps0)^{1/3} M^{1/3} (ln M)^{4/3} and exp(-delta^2 sqrt M/2^19) <= 1/4
    c1 = 8 * (324 / I(eps0)) ** (I(1) / 3) * 2 ** 18 / I(d) ** 2
    # solve M^{1/6} >= c1 (ln M)^{4/3}; iterate in log2 space
    y = I(0)
    lnc1 = iv.log(c1)
    t = mp.mpf(1000.0)
    for _ in range(200):          # t = log2 M
        t = 6 * (hi(lnc1) + mp.mpf(4) / 3 * mp.log(t * mp.log(2))) / mp.log(2)
    t = mp.ceil(t) + 1
    tI = I(int(t))
    lhs = tI * iv.log(2) / 6
    rhs = lnc1 + I(4) / 3 * iv.log(tI * iv.log(2))
    check("main: M^{1/6} >= c1 (ln M)^{4/3} at log2 M = %d" % int(t), lhs >= rhs)
    conds["main container count vs tail"] = tI
    for k, v in conds.items():
        print("  %-40s log2 M >= %s" % (k, mp.nstr(hi(v), 10)))
    L0 = max(int(mp.ceil(hi(v))) for v in conds.values())
    print("  N0' = 2^%d   (paper: 2^29400300)" % L0)
    print("THEOREM: for N >= 2^%d, ell(N) < (1 - 2^-%d) sqrt(N)." % (L0, X + 8))

if __name__ == "__main__":
    main()
