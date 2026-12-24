"""Exact checks for ORBIT_REACH7.md (Erdős #530 BOUND P8t, t-9e4c57ff2f).

Theorem A' of ORBIT_REACH7: for a lifted affine Bose-Chowla image I (N = q^2 - 1) and every x in [1, N] off I,
    |psi_I(x) - f(x/N) psi^(N)(x)| <= E'(q) := ((4 sqrt q + 3) * Lam(q) + 1/(q+1) + 1) / 2,
    Lam(q) := 2 H^2 + 3 H + pi^2/12,  H = H_{N/2} (harmonic number),
so E'(q) = O(sqrt(q) log^2 q).  The K-box smoothing of ORBIT_REACH4 is replaced by the 2-D Fourier
transform of the region D_x = {(b, b') in [1,N]^2 : x < b + b' <= x + N} (Lemma F: l^1 norm <= Lam).

Checks:
 (1) Lemma F: the exact l^1 norm sum_{k != 0} |hat 1_{D_x}(k)| (2-D FFT) at every x in [1, N] for
     q = 7, 11, 13, 19, 23, 31 is <= Lam(q); also the pointwise bound of Lemma F on each coefficient.
 (2) Lemma F at the Lemma D frequencies: (q-1) * sum_{j=1}^{q} |hat 1_D(-(q-1)j, (q-1)j)| <= 1 at every x.
 (3) Theorem A': exact deviations at every site (orbit_reach4.loads, imported unchanged) for
     q = 101, 211, 503, 1009, identity + one random affine image each, are <= E'(q).
 (4) The threshold: least q with (q-3)/4 > E'(q) (H bounded above by ln(N/2) + gamma + 1/N),
     and E'(q) vs E(q) of ORBIT_REACH4 on a range of q.
Run: python3 -B orbit_reach7.py  (in this directory)
"""

from math import sqrt, log, pi, ceil
from pathlib import Path
import random
import sys
import time

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "upper-marginal-sharp" / "terminal"))

import orbit_reach4 as R4  # noqa: E402

GAMMA = 0.5772156649015329
FQS = [7, 11, 13, 19, 23, 31]
QS = [101, 211, 503, 1009]


def harm(n):
    return float(np.sum(1.0 / np.arange(1, n + 1)))


def harm_upper(n):
    """H_n <= ln n + gamma + 1/(2n) (standard); used where n is too large to sum."""
    return log(n) + GAMMA + 1 / (2 * n)


def lam(H):
    return 2 * H * H + 3 * H + pi * pi / 12


def Eprime(q, H=None):
    N = q * q - 1
    if H is None:
        H = harm(N // 2) if N <= 10 ** 8 else harm_upper(N // 2)
    return ((4 * sqrt(q) + 3) * lam(H) + 1 / (q + 1) + 1) / 2


def hfun(k, N):
    """h(k) = 1/(2||k/N||) for k != 0 mod N (inf at 0)."""
    k = np.asarray(k) % N
    d = np.minimum(k, N - k)
    with np.errstate(divide="ignore"):
        return 1.0 / (2.0 * d / N)


def fourier_D(x, N):
    """hat 1_D(k2, k3) = N^-2 sum_{(b,b') in D} e(-(k2 b + k3 b')/N), b, b' in [1, N] (index b mod N)."""
    b = np.arange(1, N + 1)
    s = b[:, None] + b[None, :]
    ind = ((s > x) & (s <= x + N)).astype(float)
    M = np.zeros((N, N))  # rows/cols indexed by residue b mod N
    M[np.ix_(b % N, b % N)] = ind
    return np.fft.fft2(M) / (N * N)


def coeff_bound_T(N, y):
    """Pointwise bound of Lemma F for hat 1_{T_y}, T_y = {b + b' <= y}, as an N x N array."""
    lo, hi = max(1, y - N + 1), min(N, y - 1)
    m = max(0, hi - lo + 1)  # |M|
    k = np.arange(N)
    h = hfun(k, N)
    g = np.where(k == 0, m, h)
    k2, k3 = np.meshgrid(k, k, indexing="ij")
    with np.errstate(invalid="ignore"):
        gd = np.where((k2 - k3) % N == 0, m, h[(k2 - k3) % N])
        main = np.where(k3 != 0, h[k3] / 2 * (g[k2] + gd), 0.0)
    out = np.where(k3 != 0, main, main.T)  # k3 == 0: symmetry hat(k2, 0) = hat(0, k2)
    out[0, 0] = np.inf
    return out / (N * N)


def check_lemma_F(q, all_x=True):
    N = q * q - 1
    H = harm(N // 2)
    L = lam(H)
    worst, worst_dg = 0.0, 0.0
    js = np.arange(1, q + 1)
    a = (q - 1) * js % N
    for x in range(1, N + 1):
        F = np.abs(fourier_D(x, N))
        l1 = F.sum() - F[0, 0]
        assert l1 <= L, (q, x, l1, L)
        bd = coeff_bound_T(N, x + N) + coeff_bound_T(N, x)
        Fz = F.copy()
        Fz[0, 0] = 0
        assert (Fz <= bd + 1e-12).all(), (q, x)
        dgs = (q - 1) * F[(-a) % N, a].sum()
        assert dgs <= 1, (q, x, dgs)
        worst, worst_dg = max(worst, l1), max(worst_dg, dgs)
    print(f"Lemma F q={q:3d} N={N:4d}: all {N} sites x; max_x sum_(k!=0)|hat 1_D| = {worst:.3f} "
          f"<= Lam = 2H^2+3H+pi^2/12 = {L:.3f} (H = H_{N // 2} = {H:.4f}); ratio {worst / L:.3f}; "
          f"(log N)^2 = {log(N) ** 2:.2f}; pointwise coefficient bounds hold; "
          f"max_x (q-1) sum_Lemma-D |hat 1_D| = {worst_dg:.4f} <= 1")
    return worst


def main():
    t0 = time.time()
    for q in FQS:
        check_lemma_F(q)
    rng = random.Random(8537)
    print("Theorem A' vs exact deviations (orbit_reach4.loads, every site off I):")
    for q in QS:
        ep, e4 = Eprime(q), R4.E(q)
        for c, v in [(1, 0), R4.random_image(rng, q * q - 1)]:
            md = R4.loads(q, c, v)
            assert md <= ep
            print(f"  -> q={q} c={c} v={v}: dev = {md:.2f} <= E'(q) = {ep:.0f}  (E(q) of ORBIT_REACH4 = {e4:.0f}); "
                  f"dev/E'(q) = {md / ep:.5f}")
    print("E'(q) vs E(q) (ORBIT_REACH4) and q/4:")
    for q in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9, 10 ** 10, 10 ** 11, 10 ** 12]:
        H = harm_upper((q * q - 1) // 2)
        print(f"  q=1e{round(log(q, 10)):2d}: E'(q) <= {Eprime(q, H):.4e}  E(q) = {R4.E(q):.4e}  "
              f"q/4 = {q / 4:.4e}  E'/E = {Eprime(q, H) / R4.E(q):.3f}  E'/(sqrt(q) ln^2 q) = "
              f"{Eprime(q, H) / (sqrt(q) * log(q) ** 2):.3f}")

    def gap(q):  # (q-3)/4 - E'(q), with H bounded above
        return (q - 3) / 4 - Eprime(q, harm_upper((q * q - 1) // 2))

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
    # gap(q)/q is increasing beyond q0 = 100 (E'(q)/q decreases there): checked on a log grid
    grid = np.unique(np.geomspace(100, 1e14, 4000).astype(np.int64))
    r = [Eprime(int(q), harm_upper((int(q) ** 2 - 1) // 2)) / int(q) for q in grid]
    assert all(r[i + 1] < r[i] for i in range(len(r) - 1))
    print(f"Theorem A' gives psi_I(x) >= (q-3)/4 - E'(q) > 0 at every x off I for every q >= {hi} "
          f"(= {hi:.4e}; least integer with (q-3)/4 > E'(q); E'(q)/q decreasing on [100, 1e14] (4000-point grid)); "
          f"ORBIT_REACH4's threshold was 1.313e11")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
