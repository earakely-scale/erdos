"""Exact checks for ORBIT_REACH6.md (Erdős #530 BOUND P8s, t-16473a8f39).

Theorem A of ORBIT_REACH4 at the sites beyond the lift, x in (N, 2N], for lifted Bose-Chowla targets
I = {lift(c*log_t(t+g) + v mod N)} (orbit_reach3.Target, imported unchanged; f, beta, random_image
from orbit_reach4, imported unchanged).  Put w = 2N - x, eps = w/N = 2 - x/N.

 (1) Lattice area beyond N: #D_x = #{(b, b') in [1,N]^2 : x < b + b' <= x + N} = w(w+1)/2 and
     |#D_x - N^2 f(x/N)| = w/2 <= N/2, asserted at every x in (N, 2N].
 (2) Zero set: psi_I(x) = 0 at every x in N + I (psi^(N) = q - 1 there: only trivial reps) and at
     every x > X_max = b_(q) + b_(q-1) - b_(1); psi_I(X_max) >= 1.
 (3) Theorem A' at every x in (N, 2N] with x - N not in I:
       |psi_I(x) - f(x/N) psi^(N)(x)| <= E'(q, w) = min_K [ (q-1) w ceil(w/K) / (4N^2) + K beta/2 ],
     and the closed-form corollary
       psi_I(x) >= eps^2 (q-3)/4 - eps sqrt((q-1) beta/2) - beta/2 - 1/4.
 (4) Arithmetic: eps_0(q) (root of the corollary), theta_max(q) = 1 - eps_0(q), first q with
     theta_max > 0.
Run: python3 -B orbit_reach6.py  (in this directory; refuses -O)
"""

from math import sqrt, ceil
from pathlib import Path
import random
import sys
import time

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from orbit_reach4 import f, beta, random_image, E  # noqa: E402  (sets the orbit_reach3 path)
from orbit_reach3 import Target, find_red  # noqa: E402

QS = [101, 211, 503, 1009, 2003]


def E2(q, w):
    """Theorem A' error at w = 2N - x (exact min over K, K up to w)."""
    if w <= 0:
        return 0.0
    N = q * q - 1
    b = beta(q)
    K0 = max(1, int(w / N * sqrt((q - 1) / (2 * b))))
    best = None
    for K in range(max(1, K0 - 3), K0 + 5):
        val = (q - 1) * w * ceil(w / K) / (4 * N * N) + K * b / 2
        best = val if best is None else min(best, val)
    return best


def E2_vec(q, w):
    return np.array([E2(q, int(x)) for x in w])


def corollary(q, eps):
    b = beta(q)
    return eps * eps * (q - 3) / 4 - eps * np.sqrt((q - 1) * b / 2) - b / 2 - 0.25


def eps0(q):
    b = beta(q)
    a2, b1, c0 = (q - 3) / 4, sqrt((q - 1) * b / 2), b / 2 + 0.25
    return (b1 + sqrt(b1 * b1 + 4 * a2 * c0)) / (2 * a2)


def beyond(q, c, v):
    red = find_red("bose", q)
    T = Target("bose", q, red, c, v)
    N = T.N
    el = np.sort(T.elems.astype(np.int64))
    iu, ju = np.triu_indices(q, 1)
    sums = el[iu] + el[ju]
    cnt = np.zeros(3 * N + 2, dtype=np.int64)          # index y + N, y = b + b' - a
    for a in el:
        cnt += np.bincount(sums - a + N, minlength=3 * N + 2)
    xs = np.arange(N + 1, 2 * N + 1)
    z = xs - N                                         # residue rep in [1, N]
    psiZ = cnt[xs + N]
    psiN = cnt[z] + cnt[z + N] + cnt[z + 2 * N]
    inI = np.zeros(N + 1, dtype=bool)
    inI[el] = True
    onI = inI[z]
    # (2) zero set
    assert (psiZ[onI] == 0).all() and (psiN[onI] == q - 1).all()
    xmax = int(el[-1] + el[-2] - el[0])
    assert N < xmax <= 2 * N - 3                      # Lemma Z (ii): X_max <= 2N-3
    assert (psiZ[xs > xmax] == 0).all() and psiZ[xmax - N - 1] >= 1
    # (1) lattice area beyond N
    s = np.arange(0, 2 * N + 2)
    r = np.where((s >= 2) & (s <= 2 * N), np.minimum(s - 1, 2 * N + 1 - s), 0)
    cs = np.cumsum(r)
    D = cs[np.minimum(xs + N, 2 * N + 1)] - cs[xs]
    w = 2 * N - xs
    assert (D == w * (w + 1) // 2).all()
    u = xs / N
    assert np.allclose(np.abs(D - N * N * f(u)), w / 2) and (w / 2 <= N / 2).all()
    # (3) Theorem A' off N + I
    off = ~onI
    xs, z, psiZ, psiN, w, u = xs[off], z[off], psiZ[off], psiN[off], w[off], u[off]
    assert set(np.unique(psiN).tolist()) <= {(q - 3) // 2, (q - 1) // 2}
    dev = np.abs(psiZ - f(u) * psiN)
    e2 = E2_vec(q, w)
    assert (dev <= e2 + 1e-9).all()
    eps = w / N
    assert (psiZ >= corollary(q, eps) - 1e-9).all()
    assert (e2 <= E(q) + 1e-9).all()
    zero_off = xs[psiZ == 0]
    first_zero = int(zero_off.min()) if len(zero_off) else None
    pos = psiZ > 0
    # where psi_I > 0 on all of (N, N + theta N] off N + I
    if first_zero is None:
        th_meas = 1.0
    else:
        th_meas = (first_zero - 1 - N) / N
    rows = []
    for th in (0.25, 0.5, 0.75, 0.9):
        sel = xs <= N + th * N
        mn = int(psiZ[sel].min())
        rows.append(f"theta={th}: min psi_I={mn} ({mn / q:.4f} q, vs (1-theta)^2 (q-3)/4 = "
                    f"{(1 - th) ** 2 * (q - 3) / 4:.1f})")
    md = float(dev.max())
    print(f"q={q:5d} c={c} v={v} N={N}: (N,2N] has {N} sites, {int(onI.sum())} in N+I (psi_I=0, "
          f"psi^(N)=q-1), X_max={xmax} = N+{xmax - N} ({xmax / N:.6f} N), psi_I=0 beyond; "
          f"#D = w(w+1)/2 at every site; off N+I: max|psi_I - f psi^(N)| = {md:.2f} = "
          f"{md / sqrt(q):.3f} sqrt(q), max E'(q,w) = {float(e2.max()):.0f} (E(q) = {E(q):.0f}); "
          f"zeros off N+I: {len(zero_off)}, first at x/N = "
          f"{(first_zero / N) if first_zero else float('nan'):.6f} (1 - eps with eps*sqrt(q) = "
          f"{((2 * N - first_zero) / N * sqrt(q)) if first_zero else float('nan'):.3f}); "
          f"psi_I > 0 on (N, N + theta N] off N+I for theta <= {th_meas:.6f}; positive sites "
          f"{int(pos.sum())}")
    for rw in rows:
        print("    " + rw)
    return md


def main():
    t0 = time.time()
    rng = random.Random(8536)
    for q in QS:
        beyond(q, 1, 0)
        c, v = random_image(rng, q * q - 1)
        beyond(q, c, v)
    print()
    print("Corollary psi_I(x) >= eps^2 (q-3)/4 - eps sqrt((q-1) beta/2) - beta/2 - 1/4, eps = 2 - x/N:")
    for q in (10 ** 11, 10 ** 12, 10 ** 14, 10 ** 16, 10 ** 20, 10 ** 30):
        e0 = eps0(q)
        print(f"  q=1e{len(str(q)) - 1}: eps_0 = {e0:.6g} = {e0 / sqrt(beta(q) / q):.4f} sqrt(beta/q); "
              f"positive on (N, N + theta N] off N+I for theta < {1 - e0:.6g}"
              f"{'' if e0 < 1 else ' (none)'}")
    for k in range(4):
        assert abs(corollary(10 ** (12 + 2 * k), eps0(10 ** (12 + 2 * k)))) < 1e-6 * 10 ** (12 + 2 * k)
    lo, hi = 10, 10
    while eps0(hi) >= 1:
        lo, hi = hi, hi * 2
    while hi - lo > max(1, lo // 1000):
        mid = (lo + hi) // 2
        if eps0(mid) < 1:
            hi = mid
        else:
            lo = mid
    print(f"theta_max(q) = 1 - eps_0(q) > 0 (some interval right of N) once q >= {hi:.3e} (to 0.1%)")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
