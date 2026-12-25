"""Exact checks for ORBIT_REACH8.md (Erdős #530 BOUND P8u, t-99ebc37efe).

Ruzsa targets: p prime, g a primitive root, n = p(p-1),
    R = R_g = {r_i : r_i = i (mod p-1), r_i = g^i (mod p), i in Z_{p-1}},  |R| = p - 1,
an affine image A = uR + v (mod n), gcd(u, n) = 1, lifted to I in [1, n] (0 -> n).

Theorem A_R of ORBIT_REACH8: for every x in [1, n] off I, with z = u^{-1}(x - v), lam = g^(z mod p-1),
z2 = z mod p, kappa = lam (lam - z2) (nonzero off R):
  Lemma 1_R   psi^(n)(x) = (p-3)/2 if z2 = 0, else (p - 4 - eta(kappa))/2   (eta = Legendre symbol);
  Lemma W_R   |S_x(k2, k3)| <= 4 sqrt p + 2 for every (k2, k3) != (0, 0) mod n (no degenerate frequency);
  Theorem     |psi_I(x) - f(x/n) psi^(n)(x)| <= E_R(p) := ((4 sqrt p + 2) Lam + (p-3)/n) / 2,
              Lam = 2H^2 + 3H + pi^2/12, H = H_{n/2}  (Lemma F of ORBIT_REACH7, n even).

Checks:
 (1) every affine image (all g, all units u, all v) for p = 5, 7, 11, 13: brute-force integer and mod-n
     loads at every site; the hyperbola routine and Lemma 1_R agree; the Theorem bound holds at every site.
 (2) p = 17..47: every primitive root g (u = 1, v = 0) and 30 random (g, u, v): same checks.
 (3) Lemma W_R at every residue off R: all n^2 - 1 frequencies for p <= 19; for p = 23..47 all
     0 < max|k_i| <= 8 plus 300 random; identity image of every g, and one random affine image.
 (4) Lemma F (ORBIT_REACH7, imported) at modulus n: l^1 norm <= Lam at every x, p = 5, 7, 11, 13.
 (5) p = 101, 211, 503, 1009: identity + one random affine image, hyperbola routine at every site,
     Lemma 1_R at every residue, deviation <= E_R(p).
 (6) The threshold: least integer p with (p-5)/4 > E_R(p).
Run: python3 -B orbit_reach8.py  (in this directory)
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

import orbit_reach7 as R7  # noqa: E402  (also puts orbit_reach4's directory on the path)
import orbit_reach4 as R4  # noqa: E402

SMALL_ALL = [5, 7, 11, 13]
MID = [17, 19, 23, 29, 31, 37, 41, 43, 47]
FULLW = 19
BIG = [101, 211, 503, 1009]


def primes_between(a, b):
    return [q for q in range(a, b + 1) if q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))]


def prim_roots(p):
    fac = [d for d in primes_between(2, p - 1) if (p - 1) % d == 0]
    return [g for g in range(2, p) if all(pow(g, (p - 1) // d, p) != 1 for d in fac)]


class Ruzsa:
    def __init__(self, p, g):
        self.p, self.g, self.n = p, g, p * (p - 1)
        p1 = p - 1
        self.pw = np.array([pow(g, i, p) for i in range(p1)], dtype=np.int64)  # g^i
        self.log = np.zeros(p, dtype=np.int64)
        self.log[self.pw] = np.arange(p1)
        i = np.arange(p1)
        self.r = i + p1 * ((i - self.pw) % p)  # CRT(i mod p-1, g^i mod p)
        self.pt = np.full(p, -1, dtype=np.int64)  # pt[Y] = residue of the point with g^i = Y
        self.pt[self.pw] = self.r
        assert (self.r % p1 == i).all() and (self.r % p == self.pw).all()
        d = (self.r[:, None] - self.r[None, :]) % self.n
        off = d[~np.eye(p1, dtype=bool)]
        assert len(np.unique(off)) == len(off)  # Sidon mod n
        self.inv = np.zeros(p, dtype=np.int64)
        self.inv[1:] = [pow(a, p - 2, p) for a in range(1, p)]
        self.eta = np.zeros(p, dtype=np.int64)
        self.eta[1:] = [1 if pow(a, (p - 1) // 2, p) == 1 else -1 for a in range(1, p)]


def lift(r, n):
    return np.where(r == 0, n, r)


def brute(R, u, v):
    """Integer loads psi_I(x), x in [1, n], and mod-n loads psi^(n)(x mod n); x in I marked -1."""
    n = R.n
    A = lift((u * R.r + v) % n, n)
    a = A[:, None, None]
    b = A[None, :, None]
    c = A[None, None, :]
    mask = np.broadcast_to(b < c, (len(A), len(A), len(A)))
    s = np.broadcast_to(b + c - a, mask.shape)[mask]
    ints = s[(s >= 1) & (s <= n)]
    psiI = np.bincount(ints, minlength=n + 1)[1:].astype(np.int64)
    psiN = np.bincount(s % n, minlength=n).astype(np.int64)  # index residue
    inI = np.zeros(n + 1, dtype=bool)
    inI[A] = True
    psiI[inI[1:]] = -1
    return A, psiI, psiN


def lemma1(R, z):
    p, p1 = R.p, R.p - 1
    lam = R.pw[z % p1]
    z2 = z % p
    kap = lam * ((lam - z2) % p) % p
    onR = kap == 0
    val = np.where(z2 == 0, (p - 3) // 2, (p - 4 - R.eta[kap]) // 2)
    return lam, z2, kap, onR, val


def fast(R, u, v):
    """Hyperbola routine: for every residue z, x = lift(u z + v); returns x, onR, |P_x|, 2 psi_I(x)."""
    p, n = R.p, R.n
    z = np.arange(n, dtype=np.int64)
    lam, z2, kap, onR, _ = lemma1(R, z)
    x = lift((u * z + v) % n, n)
    P = np.zeros(n, dtype=np.int64)
    cnt = np.zeros(n, dtype=np.int64)
    ptl = np.where(R.pt >= 0, lift((u * R.pt + v) % n, n), 0)
    for Y in range(1, p):
        W = (lam + kap * R.inv[(Y - lam) % p]) % p
        ok = (Y != lam) & (W != 0) & (W != Y) & ~onR
        s = ptl[Y] + ptl[W]
        P += ok
        cnt += ok & (s > x) & (s <= x + n)
    return x, onR, P, cnt


def ER(p, H=None):
    n = p * (p - 1)
    if H is None:
        H = R7.harm(n // 2) if n <= 10 ** 8 else R7.harm_upper(n // 2)
    return ((4 * sqrt(p) + 2) * R7.lam(H) + (p - 3) / n) / 2


def check_image(R, u, v, do_brute=True):
    """All checks of (1)/(2)/(5) for one image; returns (dev, min psi_I)."""
    p, n = R.p, R.n
    x, onR, P, cnt = fast(R, u, v)
    z = np.arange(n)
    _, _, _, onR1, val = lemma1(R, z)
    off = ~onR
    assert (onR == np.isin(z, R.r)).all()  # kappa = 0 exactly on R
    assert (P[off] == 2 * val[off]).all()  # Lemma 1_R: |P_x| = 2 psi^(n)
    assert (cnt % 2 == 0).all()
    psiI = np.full(n + 1, -1, dtype=np.int64)
    psiI[x[off]] = cnt[off] // 2
    psiN = np.zeros(n + 1, dtype=np.int64)
    psiN[x[off]] = val[off]
    if do_brute:
        A, bI, bN = brute(R, u, v)
        assert (bI == psiI[1:]).all()
        res = x[off] % n
        assert (bN[res] == val[off]).all()
    xs = x[off]
    dev = np.abs(psiI[xs] - R4.f(xs / n) * psiN[xs]).max()
    assert dev <= ER(p), (p, u, v, dev)
    return float(dev), int(psiI[xs].min())


def random_image(rng, n):
    while True:
        u = rng.randrange(1, n)
        if gcd(u, n) == 1:
            return u, rng.randrange(n)


def weil(R, u, v, full, rng):
    p, n = R.p, R.n
    z = np.arange(n, dtype=np.int64)
    lam, z2, kap, onR, _ = lemma1(R, z)
    if full:
        K = None
    else:
        ks = [(a, b) for a in range(-8, 9) for b in range(-8, 9) if (a, b) != (0, 0)]
        ks += [(rng.randrange(n), rng.randrange(n)) for _ in range(300)]
        K = np.array([(a % n, b % n) for a, b in ks if (a % n, b % n) != (0, 0)], dtype=np.int64)
    worst = 0.0
    Ys = np.arange(1, p)
    for zz in np.nonzero(~onR)[0]:
        W = (lam[zz] + kap[zz] * R.inv[(Ys - lam[zz]) % p]) % p
        ok = (Ys != lam[zz]) & (W != 0) & (W != Ys)
        bY = (u * R.pt[Ys[ok]] + v) % n
        bW = (u * R.pt[W[ok]] + v) % n
        if full:
            k = np.arange(n)
            E2 = np.exp(2j * pi * np.outer(k, bY) / n)
            E3 = np.exp(2j * pi * np.outer(k, bW) / n)
            S = np.abs(E2 @ E3.T)
            S[0, 0] = 0
            m = S.max()
        else:
            ph = (np.outer(K[:, 0], bY) + np.outer(K[:, 1], bW)) % n
            m = np.abs(np.exp(2j * pi * ph / n).sum(axis=1)).max()
        worst = max(worst, m)
    assert worst <= 4 * sqrt(p) + 2 + 1e-9, (p, worst)
    return worst


def main():
    t0 = time.time()
    rng = random.Random(99)
    print("(1) every affine image, p = 5, 7, 11, 13 (brute force = hyperbola routine = Lemma 1_R; Theorem bound):")
    for p in SMALL_ALL:
        n = p * (p - 1)
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        cnt, worst, mn = 0, 0.0, None
        for g in prim_roots(p):
            R = Ruzsa(p, g)
            for u in units:
                for v in range(n):
                    d, m = check_image(R, u, v)
                    cnt += 1
                    worst = max(worst, d)
                    mn = m if mn is None else min(mn, m)
        print(f"  p={p:2d} n={n:3d}: {cnt} images (g in {prim_roots(p)}, {len(units)} units, all v), every site: "
              f"max dev = {worst:.3f} <= E_R = {ER(p):.1f}; dev/sqrt p = {worst / sqrt(p):.3f}; min psi_I = {mn}")
    print("(2) p = 17..47: every primitive root (u=1, v=0) + 30 random (g, u, v):")
    for p in MID:
        n = p * (p - 1)
        roots = prim_roots(p)
        worst, mn, cnt = 0.0, None, 0
        jobs = [(g, 1, 0) for g in roots] + [(rng.choice(roots),) + random_image(rng, n) for _ in range(30)]
        for g, u, v in jobs:
            d, m = check_image(Ruzsa(p, g), u, v)
            cnt += 1
            worst = max(worst, d)
            mn = m if mn is None else min(mn, m)
        print(f"  p={p:2d} n={n:4d}: {cnt} images, every site: max dev = {worst:.3f} <= E_R = {ER(p):.1f}; "
              f"dev/sqrt p = {worst / sqrt(p):.3f}; min psi_I = {mn} (min/p = {mn / p:.3f})")
    print("(3) Lemma W_R: max |S_x(k2,k3)| over residues off R and frequencies != 0, bound 4 sqrt p + 2:")
    for p in SMALL_ALL + MID:
        n = p * (p - 1)
        full = p <= FULLW
        roots = prim_roots(p)
        w = max(weil(Ruzsa(p, g), 1, 0, full, rng) for g in roots)
        g = rng.choice(roots)
        u, v = random_image(rng, n)
        wa = weil(Ruzsa(p, g), u, v, full, rng)
        print(f"  p={p:2d}: {'all n^2-1' if full else '288 small + 300 random'} frequencies; identity (all {len(roots)} g): "
              f"max|S|/sqrt p = {w / sqrt(p):.3f}; affine (g={g}, u={u}, v={v}): {wa / sqrt(p):.3f}; "
              f"bound {(4 * sqrt(p) + 2) / sqrt(p):.3f}")
    print("(4) Lemma F of ORBIT_REACH7 at modulus n = p(p-1), every x in [1, n]:")
    for p in SMALL_ALL:
        n = p * (p - 1)
        L = R7.lam(R7.harm(n // 2))
        wl = 0.0
        for x in range(1, n + 1):
            F = np.abs(R7.fourier_D(x, n))
            l1 = F.sum() - F[0, 0]
            assert l1 <= L
            wl = max(wl, l1)
        print(f"  p={p:2d} n={n:3d}: max_x sum_(k!=0) |hat 1_D| = {wl:.3f} <= Lam = {L:.3f}")
    print("(5) larger p, every site off I (hyperbola routine, Lemma 1_R at every residue):")
    for p in BIG:
        n = p * (p - 1)
        g = prim_roots(p)[0]
        R = Ruzsa(p, g)
        for u, v in [(1, 0), random_image(rng, n)]:
            d, m = check_image(R, u, v, do_brute=False)
            print(f"  p={p:4d} n={n:7d} g={g} u={u} v={v}: dev = {d:.2f} <= E_R = {ER(p):.0f}; dev/sqrt p = "
                  f"{d / sqrt(p):.3f}; min psi_I = {m} (min/p = {m / p:.4f})")

    def gap(p):
        return (p - 5) / 4 - ER(p, R7.harm_upper(p * (p - 1) // 2))

    lo, hi = 10, 10
    while gap(hi) <= 0:
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if gap(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert gap(hi) > 0 >= gap(hi - 1)
    grid = np.unique(np.geomspace(100, 1e14, 4000).astype(np.int64))
    r = [ER(int(q), R7.harm_upper(int(q) * (int(q) - 1) // 2)) / int(q) for q in grid]
    assert all(r[i + 1] < r[i] for i in range(len(r) - 1))
    print(f"(6) psi_I(x) >= (p-5)/4 - E_R(p) > 0 at every x off I for every prime p >= {hi} (= {hi:.4e}; least "
          f"integer with (p-5)/4 > E_R(p), H bounded above; E_R(p)/p decreasing on [100, 1e14], 4000-point grid)")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
