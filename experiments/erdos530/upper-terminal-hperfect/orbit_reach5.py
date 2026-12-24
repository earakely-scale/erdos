"""Exact checks for ORBIT_REACH5.md (Erdős #530 BOUND P8r, t-25984ba3c8).

Lifted Singer targets I = {lift(c*L(u) + v mod N) : u in P(V)}, V = span(1, t) in F_{q^3},
N = q^2 + q + 1, built by orbit_reach3.Target("singer", ...) (imported unchanged; orbit_reach4's f
is imported unchanged too).  Three checks:

 (1) Weil step / Lemma D'.  For every residue z not in the image (q = 5, 7, 11, 13: all N^2 - 1
     frequencies; q = 31, 43, 61: all 0 < max|k_i| <= 12 plus 800 seeded random frequencies;
     identity and one random affine image each), the ordered point set
       P_z = {(b, b') : b != b' in I, b + b' - z in I mod N}
     is the graph of a fixed-point-free part of an involution of P^1(F_q) (each point has at most
     one partner, symmetric), |P_z| in {q - 1, q + 1} with q(q+1)/2 and q(q-1)/2 residues
     (secant / passant lines), and
       |S_z(k2, k3)| = |sum_{(b,b') in P_z} e((k2 b + k3 b')/N)| <= 5 sqrt(q) + 3   and   < |P_z|
     at every checked (k2, k3) != (0, 0) (sampled runs also take every pair of cubic characters
     when 3 | N).  |S| = |P_z| happens only at q = 7 (two cubic frequencies at one residue), where
     Weil allows it (5 sqrt(7) + 3 > 6); it is asserted absent whenever 5 sqrt(q) + 3 < |P_z|.
 (2) Exact loads at every site x in [1, N] off I for q in QS (identity + one affine image):
     psi_I(x), psi^(N)(x) (three-copy sum, Lemma 2 of ORBIT_REACH3), the deviation
     psi_I(x) - f(x/N) psi^(N)(x), compared with the explicit bound E_S(q) of Theorem A_S.
 (3) E_S(q) at the L = 6 Singer prime q = 1679479 of ORBIT_REACH3 and the first q where
     Theorem A_S is non-vacuous.
Run: python3 -B orbit_reach5.py  (in this directory)
"""

from math import gcd, sqrt, log, ceil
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

from orbit_reach3 import Target, find_red  # noqa: E402
from orbit_reach4 import f  # noqa: E402

WEIL_QS = [5, 7, 11, 13]
WEIL_QS_SAMPLED = [31, 43, 61]
QS = [101, 211, 503, 1009]


def beta_S(q):
    N = q * q + q + 1
    return (5 * sqrt(q) + 3) * (2 + log(N)) ** 2


def E_S(q):
    """Theorem A_S: |psi_I(x) - f(x/N) psi^(N)(x)| <= E_S(q) for every x in [1, N] off I."""
    N = q * q + q + 1
    b = beta_S(q)
    K0 = max(1, int(sqrt(2 * (q + 1) / b)))
    best = None
    for K in range(max(1, K0 - 3), K0 + 4):
        val = (q + 1) / 2 * (3 / N + 2 * ceil(N / K) / N) + K * b / 2
        best = val if best is None else min(best, val)
    return best


def random_image(rng, N):
    while True:
        c = rng.randrange(2, N)
        if gcd(c, N) == 1:
            return c, rng.randrange(N)


def weil_check(q, c, v, sample=False):
    red = find_red("singer", q)
    T = Target("singer", q, red, c, v)
    N, el = T.N, T.elems
    n = q + 1
    res = el % N
    inI = set(res.tolist())
    pts = {}
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            for k in range(n):
                x = (int(res[i]) + int(res[j]) - int(res[k])) % N
                pts.setdefault(x, []).append((i, j))
    if sample:
        r2 = np.random.default_rng(q)
        small = np.array([(a % N, b % N) for a in range(-12, 13) for b in range(-12, 13) if a or b])
        extra = [small, r2.integers(0, N, size=(800, 2))]
        if N % 3 == 0:  # all pairs of cubic characters (the family that is |S| = |P_z| at q = 7)
            extra.append(np.array([(a * N // 3, b * N // 3) for a in range(3) for b in range(3) if a or b]))
        freq = np.concatenate(extra)
        freq = freq[(freq[:, 0] != 0) | (freq[:, 1] != 0)]
    else:
        g2, g3 = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
        freq = np.stack([g2.ravel(), g3.ravel()], axis=1)[1:]
    bound = 5 * sqrt(q) + 3
    worst, worst_ratio, nz, accidents = 0.0, 0.0, 0, []
    sizes = {q - 1: 0, q + 1: 0}
    for x in range(N):
        if x in inI:
            continue
        nz += 1
        pr = pts[x]
        # Lemma 1': P_z is an involution graph minus its fixed points
        partner = {}
        for i, j in pr:
            assert i not in partner
            partner[i] = j
        assert all(partner[j] == i for i, j in pr)
        m = len(pr)
        assert m in sizes
        sizes[m] += 1
        P = np.array([(int(el[i]), int(el[j])) for i, j in pr], dtype=np.float64)
        S = np.abs(np.exp(2j * np.pi * ((freq[:, :1] * P[:, 0] + freq[:, 1:] * P[:, 1]) % N) / N).sum(axis=1))
        assert (S <= bound + 1e-6).all(), (x, float(S.max()))
        full = freq[S >= m - 1e-6]
        if len(full):
            # Lemma D' says no frequency is degenerate; |S| = |P_z| can only be a small-q accident,
            # allowed by Weil only while 5 sqrt(q) + 3 >= |P_z|
            assert bound >= m, (x, full.tolist())
            accidents.append((x, m, sorted(map(tuple, full.tolist()))))
        worst = max(worst, float(S.max()) / sqrt(q))
        if not len(full):
            worst_ratio = max(worst_ratio, float(S.max()) / m)
    assert nz == q * q
    assert sizes == {q - 1: q * (q + 1) // 2, q + 1: q * (q - 1) // 2}, sizes
    how = "sampled (all 0<max|k|<=12, 800 random)" if sample else "all N^2-1"
    print(f"Weil check q={q} red={red} c={c} v={v} N={N}: {nz} residues off I "
          f"({sizes[q - 1]} with |P|=q-1, {sizes[q + 1]} with |P|=q+1), {how} frequencies each; "
          f"max |S|/sqrt(q) = {worst:.3f} (bound 5 + 3/sqrt(q) = {5 + 3 / sqrt(q):.3f}); "
          f"max |S|/|P_z| = {worst_ratio:.3f} < 1 off the accidents; "
          + (f"|S| = |P_z| accidents (Weil-allowed, 5 sqrt(q) + 3 >= |P_z|): {accidents}" if accidents
             else "no frequency with |S| = |P_z| at any residue"))
    return worst


def loads(q, c, v):
    red = find_red("singer", q)
    T = Target("singer", q, red, c, v)
    N = T.N
    n = q + 1
    el = np.sort(T.elems.astype(np.int64))
    iu, ju = np.triu_indices(n, 1)
    sums = el[iu] + el[ju]
    cnt = np.zeros(3 * N + 2, dtype=np.int64)
    for a in el:
        cnt += np.bincount(sums - a + N, minlength=3 * N + 2)
    xs = np.arange(1, N + 1)
    psiZ = cnt[xs + N]
    psiN = cnt[xs] + cnt[xs + N] + cnt[xs + 2 * N]
    off = np.ones(N, dtype=bool)
    off[el - 1] = False
    xs, psiZ, psiN = xs[off], psiZ[off], psiN[off]
    assert len(xs) == q * q
    vals, counts = np.unique(psiN, return_counts=True)
    # Lemma 1' (x off I): psi^(N) = (q-1)/2 on q(q+1)/2 sites (secant), (q+1)/2 on q(q-1)/2 (passant)
    assert dict(zip(vals.tolist(), counts.tolist())) == {(q - 1) // 2: q * (q + 1) // 2, (q + 1) // 2: q * (q - 1) // 2}
    s = np.arange(0, 2 * N + 2)
    r = np.where((s >= 2) & (s <= 2 * N), np.minimum(s - 1, 2 * N + 1 - s), 0)
    cs = np.cumsum(r)
    D = cs[xs + N] - cs[xs]
    u = xs / N
    assert (np.abs(D - N * N * f(u)) <= N).all()
    dev = psiZ - f(u) * psiN
    md = float(np.abs(dev).max())
    e = E_S(q)
    assert md <= e
    assert (psiZ >= (q - 1) / 4 - e).all()
    lo = int(psiZ.min())
    ulo = float(u[np.argmin(psiZ)])
    print(f"q={q:5d} c={c} v={v} N={N}: sites off I {len(xs)}, min psi_I = {lo} = {lo / q:.4f} q "
          f"(at x/N={ulo:.4f}), psi^(N) in {sorted(set(psiN.tolist()))}, "
          f"max|psi_I - f psi^(N)| = {md:.2f} = {md / sqrt(q):.3f} sqrt(q) = {md / q ** 0.75:.3f} q^(3/4); "
          f"E_S(q) = {e:.0f}; mean |dev| = {float(np.abs(dev).mean()):.2f}")
    return md


def main():
    t0 = time.time()
    rng = random.Random(8531)
    for q in WEIL_QS:
        N = q * q + q + 1
        weil_check(q, 1, 0)
        c, v = random_image(rng, N)
        weil_check(q, c, v)
    for q in WEIL_QS_SAMPLED:
        N = q * q + q + 1
        weil_check(q, 1, 0, sample=True)
        c, v = random_image(rng, N)
        weil_check(q, c, v, sample=True)
    for q in QS:
        loads(q, 1, 0)
        c, v = random_image(rng, q * q + q + 1)
        loads(q, c, v)
    q6 = 1679479
    print(f"L=6 Singer prime q={q6}: beta_S={beta_S(q6):.0f}, E_S(q)={E_S(q6):.0f} vs (q-1)/4={(q6 - 1) / 4:.0f} "
          f"(Theorem A_S vacuous there)")
    lo, hi = 10, 10
    while (hi - 1) / 4 <= E_S(hi):
        lo, hi = hi, hi * 2
    while hi - lo > max(1, lo // 1000):
        mid = (lo + hi) // 2
        if (mid - 1) / 4 > E_S(mid):
            hi = mid
        else:
            lo = mid
    print(f"Theorem A_S gives psi_I(x) >= (q-1)/4 - E_S(q) > 0 for every x off I once q >= {hi:.3e} (to 0.1%)")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
