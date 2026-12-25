"""Exact checks for ORBIT_REACH9.md (Erdős #530 BOUND P8v, t-efa01a27ee).

Ruzsa targets as in ORBIT_REACH8: p prime, g a primitive root, n = p(p-1), R = R_g, an affine image
uR + v (mod n), gcd(u, n) = 1, lifted to I in [1, n] (0 -> n).  Sites x in (n, 2n].

Lemma Z_R:  (i)  psi_I(x) = 0 and psi^(n)(x) = p - 2 for x in n + I;
            (ii) psi_I(x) = 0 for x > X_max = b_(p-1) + b_(p-2) - b_(1), and X_max <= 2n - 3;
            (iii) psi_I(X_max) >= 1.
Theorem A'_R: for x in (n, 2n], x - n not in I, w = 2n - x, f(u) = (2 - u)^2 / 2,
            |psi_I(x) - f(x/n) psi^(n)(x)| <= E'_R(p, w) := (4 sqrt p + 2) Lam / 4 + (p - 3) w / (4 n^2),
            Lam = 2H^2 + 3H + pi^2/12, H = H_{n/2}  (Lemma F of ORBIT_REACH7 for the single triangle T_x).
Corollary:  psi_I(x) >= L_p(eps) := eps^2 (p-5)/4 - eps (p-3)/(4n) - (4 sqrt p + 2) Lam / 4, eps = w/n.

Checks:
 (1) every affine image (all g, all units u, all v) for p = 5, 7, 11, 13: brute-force integer loads on
     (n, 2n] and mod-n loads; hyperbola routine = brute force; Lemma 1_R off n + I; Lemma Z_R; Theorem
     A'_R and the corollary at every site.
 (2) p = 17..47: every primitive root (u = 1, v = 0) and 30 random (g, u, v): the same checks.
 (3) the half Lemma F bound: sum_(k!=0) |hat 1_{D_x}| <= Lam/2 at every x in (n, 2n], p = 5, 7, 11, 13
     (exact 2-D FFT, orbit_reach7.fourier_D imported unchanged).
 (4) p = 101, 211, 503, 1009: identity + one random image, hyperbola routine at every site of (n, 2n]:
     deviation, X_max, first zero off n + I, min psi_I on (n, n + theta n], run time.
 (5) the thresholds: least p with L_p(1) > 0, and theta_max(p) = 1 - eps_0(p) at sample p.
Run: python3 -B orbit_reach9.py  (in this directory)
"""

from math import sqrt, gcd, pi
from pathlib import Path
import random
import sys
import time

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import orbit_reach8 as R8  # noqa: E402
import orbit_reach7 as R7  # noqa: E402
import orbit_reach4 as R4  # noqa: E402

SMALL_ALL = [5, 7, 11, 13]
MID = [17, 19, 23, 29, 31, 37, 41, 43, 47]
BIG = [101, 211, 503, 1009]
THETAS = [0.25, 0.5, 0.75, 0.9]


def H_of(n):
    return R7.harm(n // 2) if n <= 10 ** 8 else R7.harm_upper(n // 2)


def Eprime(p, w, H=None):
    n = p * (p - 1)
    if H is None:
        H = H_of(n)
    return (4 * sqrt(p) + 2) * R7.lam(H) / 4 + (p - 3) * w / (4 * n * n)


def lower(p, eps, H=None):
    n = p * (p - 1)
    if H is None:
        H = H_of(n)
    return eps * eps * (p - 5) / 4 - eps * (p - 3) / (4 * n) - (4 * sqrt(p) + 2) * R7.lam(H) / 4


def brute_hi(R, u, v):
    """psi_I(x) for x in (n, 2n] (index x - n - 1) and psi^(n) by residue, by brute force over triples."""
    n = R.n
    A = R8.lift((u * R.r + v) % n, n)
    a = A[:, None, None]
    b = A[None, :, None]
    c = A[None, None, :]
    mask = np.broadcast_to(b < c, (len(A), len(A), len(A)))
    s = np.broadcast_to(b + c - a, mask.shape)[mask]
    hi = s[(s > n) & (s <= 2 * n)] - n
    psiI = np.bincount(hi, minlength=n + 1)[1:].astype(np.int64)
    psiN = np.bincount(s % n, minlength=n).astype(np.int64)
    return A, psiI, psiN


def fast_hi(R, u, v):
    """Hyperbola routine on (n, 2n]: for each residue z, x = n + lift(u z + v); returns x, onR, |P_x|, 2 psi_I."""
    p, n = R.p, R.n
    z = np.arange(n, dtype=np.int64)
    lam, z2, kap, onR, _ = R8.lemma1(R, z)
    x = n + R8.lift((u * z + v) % n, n)
    P = np.zeros(n, dtype=np.int64)
    cnt = np.zeros(n, dtype=np.int64)
    ptl = np.where(R.pt >= 0, R8.lift((u * R.pt + v) % n, n), 0)
    for Y in range(1, p):
        W = (lam + kap * R.inv[(Y - lam) % p]) % p
        ok = (Y != lam) & (W != 0) & (W != Y) & ~onR
        s = ptl[Y] + ptl[W]
        P += ok
        cnt += ok & (s > x)  # s <= 2n - 1 < x + n: the upper constraint is void
    return x, onR, P, cnt


def check_image(R, u, v, do_brute=True, H=None):
    """All checks for one image; returns a dict of measured values."""
    p, n = R.p, R.n
    if H is None:
        H = H_of(n)
    x, onR, P, cnt = fast_hi(R, u, v)
    z = np.arange(n)
    _, _, _, _, val = R8.lemma1(R, z)
    off = ~onR
    assert (onR == np.isin(z, R.r)).all()
    assert (P[off] == 2 * val[off]).all()  # Lemma 1_R at the residue of x
    assert (cnt % 2 == 0).all()
    psiI = np.zeros(n, dtype=np.int64)  # index x - n - 1
    psiI[x - n - 1] = cnt // 2  # cnt = 0 on onR: Lemma Z_R (i) for the routine
    psiN = np.zeros(n, dtype=np.int64)
    psiN[x[off] - n - 1] = val[off]
    A = R8.lift((u * R.r + v) % n, n)
    inS = np.zeros(n, dtype=bool)  # x in n + I
    inS[A - 1] = True
    assert (inS[x - n - 1] == onR).all()
    if do_brute:
        A2, bI, bN = brute_hi(R, u, v)
        assert (bI == psiI).all()
        assert (bI[inS] == 0).all()  # Lemma Z_R (i), brute force
        assert (bN[A % n] == p - 2).all()  # psi^(n) = p - 2 on n + I
        assert (bN[x[off] % n] == val[off]).all()
    # Lemma Z_R (ii), (iii)
    As = np.sort(A)
    Xmax = int(As[-1] + As[-2] - As[0])
    assert Xmax <= 2 * n - 3
    assert (psiI[Xmax - n:] == 0).all()  # x > Xmax
    if Xmax > n:
        assert psiI[Xmax - n - 1] >= 1
    else:  # then no site of (n, 2n] is reached at all; (iii) is checked at X_max <= n by brute force
        assert (psiI == 0).all()
        if do_brute:
            assert ((np.broadcast_to(A[None, :, None] + A[None, None, :] - A[:, None, None], (len(A),) * 3)
                     == Xmax) & (A[None, :, None] < A[None, None, :])).any()
    # Theorem A'_R and the corollary at every site off n + I
    xs = np.arange(n + 1, 2 * n + 1)
    w = 2 * n - xs
    good = ~inS
    dev = np.abs(psiI - R4.f(xs / n) * psiN)
    bound = Eprime(p, w, H)
    assert (dev[good] <= bound[good]).all(), (p, u, v)
    assert (bound <= R8.ER(p) + 1e-9).all()  # E'_R <= E_R of ORBIT_REACH8
    assert (psiI[good] >= lower(p, w[good] / n, H) - 1e-9).all()
    zeros = np.nonzero(good & (psiI == 0))[0]
    first0 = int(xs[zeros[0]]) if len(zeros) else None
    mins = {}
    for th in THETAS:
        sel = good & (xs <= n + th * n)
        mins[th] = int(psiI[sel].min())
    return dict(dev=float(dev[good].max()), Xmax=Xmax, first0=first0, mins=mins)


def main():
    t0 = time.time()
    rng = random.Random(8537)
    print("(1) every affine image, p = 5, 7, 11, 13, every site x in (n, 2n] (brute force = hyperbola routine;"
          " Lemma 1_R; Lemma Z_R; Theorem A'_R; corollary):")
    for p in SMALL_ALL:
        n = p * (p - 1)
        H = H_of(n)
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        cnt, worst, gap, low = 0, 0.0, 2 * n, 0
        for g in R8.prim_roots(p):
            R = R8.Ruzsa(p, g)
            for u in units:
                for v in range(n):
                    d = check_image(R, u, v, H=H)
                    cnt += 1
                    worst = max(worst, d["dev"])
                    gap = min(gap, 2 * n - d["Xmax"])
                    low += d["Xmax"] <= n
        print(f"  p={p:2d} n={n:3d}: {cnt} images, all checks at all {n} sites each; max dev = {worst:.3f} <= "
              f"max_w E'_R = {Eprime(p, n, H):.1f}; dev/sqrt p = {worst / sqrt(p):.3f}; min 2n - X_max = {gap}; "
              f"images with X_max <= n: {low}")
    print("(2) p = 17..47: every primitive root (u=1, v=0) + 30 random (g, u, v), brute force included:")
    for p in MID:
        n = p * (p - 1)
        H = H_of(n)
        roots = R8.prim_roots(p)
        jobs = [(g, 1, 0) for g in roots] + [(rng.choice(roots),) + R8.random_image(rng, n) for _ in range(30)]
        worst, gap = 0.0, 2 * n
        for g, u, v in jobs:
            d = check_image(R8.Ruzsa(p, g), u, v, H=H)
            worst = max(worst, d["dev"])
            gap = min(gap, 2 * n - d["Xmax"])
        print(f"  p={p:2d} n={n:4d}: {len(jobs)} images: max dev = {worst:.3f}; dev/sqrt p = {worst / sqrt(p):.3f}; "
              f"min 2n - X_max = {gap}")
    print("(3) half Lemma F on (n, 2n]: D_x = [1,n]^2 minus T_x, so sum_(k!=0)|hat 1_D| = sum_(k!=0)|hat 1_T_x|"
          " <= Lam/2:")
    for p in SMALL_ALL:
        n = p * (p - 1)
        L = R7.lam(H_of(n))
        wl = 0.0
        for x in range(n + 1, 2 * n + 1):
            F = np.abs(R7.fourier_D(x, n))
            l1 = F.sum() - F[0, 0]
            assert l1 <= L / 2
            w = 2 * n - x
            assert abs(F[0, 0] * n * n - w * (w + 1) / 2) < 1e-6  # #D_x = w(w+1)/2
            wl = max(wl, l1)
        print(f"  p={p:2d} n={n:3d}: max_x sum_(k!=0)|hat 1_D| = {wl:.3f} <= Lam/2 = {L / 2:.3f}; #D_x = w(w+1)/2")
    print("(4) larger p, every site of (n, 2n] (hyperbola routine, Lemma 1_R at every residue):")
    for p in BIG:
        n = p * (p - 1)
        g = R8.prim_roots(p)[0]
        R = R8.Ruzsa(p, g)
        for u, v in [(1, 0), R8.random_image(rng, n)]:
            t1 = time.time()
            d = check_image(R, u, v, do_brute=False)
            el = time.time() - t1
            f0 = d["first0"]
            f0s = "none" if f0 is None else f"{f0 / n:.4f} (eps sqrt p = {(2 * n - f0) / n * sqrt(p):.2f})"
            ms = ", ".join(f"{th}: {m}" for th, m in d["mins"].items())
            print(f"  p={p:4d} g={g} u={u} v={v}: X_max/n = {d['Xmax'] / n:.4f}; dev = {d['dev']:.2f} "
                  f"(dev/sqrt p = {d['dev'] / sqrt(p):.3f}) <= E'_R = {Eprime(p, n):.0f}; first 0 off n+I at x/n = "
                  f"{f0s}; min psi_I on (n, n+theta n] off n+I: {ms} (vs (p-5)/16 = {(p - 5) / 16:.1f} at 0.5)")
            print(f"  p={p} u={u}: {el:.1f} s", file=sys.stderr)

    def gap1(p):
        return lower(p, 1.0, R7.harm_upper(p * (p - 1) // 2))

    lo, hi = 10, 10
    while gap1(hi) <= 0:
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if gap1(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert gap1(hi) > 0 >= gap1(hi - 1)
    grid = np.unique(np.geomspace(100, 1e20, 4000).astype(np.float64))
    r = [-lower(q, 1.0, R7.harm_upper(q * (q - 1) / 2)) / q for q in grid]
    assert all(r[i + 1] < r[i] for i in range(len(r) - 1))
    print(f"(5) L_p(1) > 0 for every p >= {hi} (= {hi:.4e}; least integer, H bounded above; "
          f"-L_p(1)/p decreasing on [100, 1e20], 4000-point grid); ORBIT_REACH8's [1,n] threshold is 7.6192e+08")
    for q in [1e10, 1e12, 1e14, 1e16, 1e20]:
        n = q * (q - 1)
        H = R7.harm_upper(n / 2)
        a, b, c = (q - 5) / 4, (q - 3) / (4 * n), (4 * sqrt(q) + 2) * R7.lam(H) / 4
        e0 = (b + sqrt(b * b + 4 * a * c)) / (2 * a)
        assert abs(lower(q, e0, H)) < 1e-6 * c
        print(f"  p = {q:.0e}: eps_0 = {e0:.4f}, theta_max = 1 - eps_0 = {1 - e0:.4f}; "
              f"eps_0 / sqrt(Lam sqrt p / p) = {e0 / sqrt(R7.lam(H) * sqrt(q) / q):.4f}")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
