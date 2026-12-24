"""Exact checks for ORBIT_REACH4.md (Erdős #530 BOUND P8q, t-8f338340de).

Lifted Bose-Chowla targets I = {lift(c*log_t(t+g) + v mod N) : g in F_q}, N = q^2 - 1, built by
orbit_reach3.Target (imported unchanged).  Three checks:

 (1) Weil step.  For every residue z not in the image (q = 7, 11, 13 all frequencies; q = 31, 43, 61
     a frequency sample; identity and one random affine
     image), the ordered point set P_z = {(b, b') : b != b' in I, b + b' - z in I mod N} has
       |S_z(k2, k3)| = |sum_{(b,b') in P_z} e((k2 b + k3 b')/N)| <= 4 sqrt(q) + 3
     at every checked (k2, k3) != (0, 0) mod N outside the q frequencies k2 = -k3 in (q-1)Z_N, and
     those q frequencies have |S| = |P_z| at exactly one residue: z* with t^{z*} = 2t - A, moved by
     the affine map (Lemma D of ORBIT_REACH4).
 (2) Exact loads at every site x in [1, N] off I for q in QS (identity + one affine image):
     psi_I(x), psi^(N)(x) (three-copy sum, Lemma 2 of ORBIT_REACH3), the deviation
     psi_I(x) - f(x/N) psi^(N)(x), compared with the explicit bound E(q) of Theorem A.
 (3) E(q) at the L = 6 Bose prime q = 1679609 of ORBIT_REACH3 and the first q where Theorem A is
     non-vacuous.
Run: python3 -B orbit_reach4.py  (in this directory)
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

WEIL_QS = [7, 11, 13]
WEIL_QS_SAMPLED = [31, 43, 61]
QS = [101, 211, 503, 1009, 2003]


def f(u):
    """Density of U1 + U2 - U3 on [0, 2] (u array)."""
    return np.where(u <= 1, (1 + 2 * u - 2 * u * u) / 2, (2 - u) ** 2 / 2)


def beta(q):
    N = q * q - 1
    return (4 * sqrt(q) + 3) * (2 + log(N)) ** 2 + 1


def E(q):
    """Theorem A: |psi_I(x) - f(x/N) psi^(N)(x)| <= E(q) for every x in [1, N] off I."""
    N = q * q - 1
    b = beta(q)
    K0 = max(1, int(sqrt(2 * (q - 1) / b)))
    best = None
    for K in range(max(1, K0 - 3), K0 + 4):
        val = (q - 1) / 2 * (3 / N + 2 * ceil(N / K) / N) + K * b / 2
        best = val if best is None else min(best, val)
    return best


def random_image(rng, N):
    while True:
        c = rng.randrange(2, N)
        if gcd(c, N) == 1:
            return c, rng.randrange(N)


def weil_check(q, c, v, sample=False):
    red = find_red("bose", q)
    T = Target("bose", q, red, c, v)
    N, el = T.N, T.elems
    B, A = red
    # z* : t^{z*} = 2t - A as a residue of the image: x* = c * log(2t - A) + v
    F = T.F
    pw, cur = {}, [1, 0]
    for k in range(N):
        pw[tuple(cur)] = k
        cur = F.mul(cur, [0, 1])
    zstar = pw[((-A) % q, 2)]
    xstar = (c * zstar + v) % N
    res = el % N
    inI = set(res.tolist())
    pts = {}
    for i in range(q):
        for j in range(q):
            if i == j:
                continue
            for k in range(q):
                x = (int(res[i]) + int(res[j]) - int(res[k])) % N
                pts.setdefault(x, []).append((int(el[i]), int(el[j])))
    js = np.arange(1, q + 1) * (q - 1) % N
    dg = np.stack([(-js) % N, js], axis=1)  # the q frequencies of Lemma D
    if sample:
        r2 = np.random.default_rng(q)
        small = np.array([(a % N, b % N) for a in range(-12, 13) for b in range(-12, 13) if a or b])
        freq = np.concatenate([small, r2.integers(0, N, size=(800, 2)), dg])
        freq = freq[(freq[:, 0] != 0) | (freq[:, 1] != 0)]
    else:
        g2, g3 = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
        freq = np.stack([g2.ravel(), g3.ravel()], axis=1)[1:]
    isdg = np.zeros(len(freq), dtype=bool)
    dgset = set(map(tuple, dg.tolist()))
    for i, fr in enumerate(freq.tolist()):
        isdg[i] = tuple(fr) in dgset
    assert isdg.sum() == q
    bound = 4 * sqrt(q) + 3
    worst, nz, full_sites = 0.0, 0, []
    for x in range(N):
        if x in inI:
            continue
        nz += 1
        P = np.array(pts[x], dtype=np.float64)
        n = len(P)
        assert n in (q - 1, q - 3)  # Lemma 1 of ORBIT_REACH3 (ordered pairs)
        S = np.abs(np.exp(2j * np.pi * ((freq[:, :1] * P[:, 0] + freq[:, 1:] * P[:, 1]) % N) / N).sum(axis=1))
        if np.allclose(S[isdg], n):
            full_sites.append(x)
            sd = S[~isdg]
        else:
            sd = S
        assert (sd <= bound + 1e-6).all(), (x, float(sd.max()))
        worst = max(worst, float(sd.max()) / sqrt(q))
    assert full_sites == [xstar], (full_sites, xstar)
    how = "sampled (all |k|<=12, 800 random, the q of Lemma D)" if sample else "all N^2-1"
    print(f"Weil check q={q} c={c} v={v} N={N}: {nz} residues off I, {how} frequencies each; "
          f"max |S|/sqrt(q) = {worst:.3f} (bound 4 + 3/sqrt(q) = {4 + 3 / sqrt(q):.3f}) except at the single "
          f"residue {xstar} = c*log(2t-A)+v, where |S| = |P_z| on all q "
          f"frequencies (-(q-1)j, (q-1)j)")
    return worst


def loads(q, c, v):
    red = find_red("bose", q)
    T = Target("bose", q, red, c, v)
    N = T.N
    el = np.sort(T.elems.astype(np.int64))
    iu, ju = np.triu_indices(q, 1)
    sums = el[iu] + el[ju]
    # integer copies y = b + b' - a in [2 - N, 2N - 1]; offset by N
    cnt = np.zeros(3 * N + 2, dtype=np.int64)
    for a in el:
        cnt += np.bincount(sums - a + N, minlength=3 * N + 2)
    xs = np.arange(1, N + 1)
    psiZ = cnt[xs + N]
    psiN = cnt[xs] + cnt[xs + N] + cnt[xs + 2 * N]
    off = np.ones(N, dtype=bool)
    off[el - 1] = False
    xs, psiZ, psiN = xs[off], psiZ[off], psiN[off]
    assert set(np.unique(psiN).tolist()) <= {(q - 3) // 2, (q - 1) // 2}  # Lemma 1, x off I
    # lattice area #D vs N^2 f(u) (used in Theorem A): |#D - N^2 f| <= N
    s = np.arange(0, 2 * N + 2)
    r = np.where((s >= 2) & (s <= 2 * N), np.minimum(s - 1, 2 * N + 1 - s), 0)
    cs = np.cumsum(r)
    D = cs[xs + N] - cs[xs]
    u = xs / N
    assert (np.abs(D - N * N * f(u)) <= N).all()
    dev = psiZ - f(u) * psiN
    md = float(np.abs(dev).max())
    e = E(q)
    assert md <= e
    lo = int(psiZ.min())
    ulo = float(u[np.argmin(psiZ)])
    print(f"q={q:5d} c={c} v={v}: sites off I {len(xs)}, min psi_I = {lo} = {lo / q:.4f} q "
          f"(at x/N={ulo:.4f}), psi^(N) in {sorted(set(psiN.tolist()))}, "
          f"max|psi_I - f psi^(N)| = {md:.2f} = {md / sqrt(q):.3f} sqrt(q) = {md / q ** 0.75:.3f} q^(3/4); "
          f"E(q) = {e:.0f}; mean |dev| = {float(np.abs(dev).mean()):.2f}")
    return md


def main():
    t0 = time.time()
    rng = random.Random(8530)
    for q in WEIL_QS:
        weil_check(q, 1, 0)
        c, v = random_image(rng, q * q - 1)
        weil_check(q, c, v)
    for q in WEIL_QS_SAMPLED:
        weil_check(q, 1, 0, sample=True)
        c, v = random_image(rng, q * q - 1)
        weil_check(q, c, v, sample=True)
    for q in QS:
        loads(q, 1, 0)
        c, v = random_image(rng, q * q - 1)
        loads(q, c, v)
    q6 = 1679609
    print(f"L=6 Bose prime q={q6}: beta={beta(q6):.0f}, E(q)={E(q6):.0f} vs (q-3)/4={(q6 - 3) / 4:.0f} "
          f"(Theorem A vacuous there); ORBIT_REACH3 measured ratio deviation <= 0.0016 -> "
          f"<= {0.0016 * (q6 - 1) / 2:.0f} = {0.0016 * (q6 - 1) / 2 / sqrt(q6):.2f} sqrt(q)")
    # first power of 2 (then bisection) where (q - 3)/4 > E(q)
    lo, hi = 10, 10
    while (hi - 3) / 4 <= E(hi):
        lo, hi = hi, hi * 2
    while hi - lo > max(1, lo // 1000):
        mid = (lo + hi) // 2
        if (mid - 3) / 4 > E(mid):
            hi = mid
        else:
            lo = mid
    print(f"Theorem A gives psi_I(x) >= (q-3)/4 - E(q) > 0 for every x off I once q >= {hi:.3e} (to 0.1%)")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
