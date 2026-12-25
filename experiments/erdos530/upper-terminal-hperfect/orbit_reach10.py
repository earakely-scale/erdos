"""Exact checks for ORBIT_REACH10.md (Erdős #530 BOUND P8w, t-c28713eb64).

For a lifted Sidon target I in [1, M] (Bose-Chowla, M = N = q^2 - 1, ORBIT_REACH6; Ruzsa, M = n = p(p-1),
ORBIT_REACH9) and x in (M, 2M], psi_I(x) = #{a in I, b < b' in I : b + b' - a = x}.  This script finds,
exactly, for every image it runs:
  x0     = the FIRST zero of psi_I off M + I in (M, 2M]  (psi_I > 0 on (M, x0) off M + I),
  X_max  = b_(top) + b_(top-1) - b_(bottom), the LAST positive site (Lemma Z / Z_R (ii), (iii)),
  the number of zeros off M + I in [x0, X_max] and eps0 * sqrt(q) with eps0 = (2M - x0) / M.

Method (exact, no sampling):
 (A) lower bound: psi_sub(x) = # triples with a among the K = 48 smallest points; psi_sub > 0
     certifies psi_I > 0.
 (B) let lo be the first site off M + I with psi_sub = 0. On [lo, 2M] only b, b' > lo - M and
     a <= 2M - lo occur (b + b' > x as a >= 1; a = b + b' - x <= 2M - x): an exact window bincount.
     x0 is its first zero off M + I.
Cross-checks: (A)-(B) equal a full bincount of all triples (as in orbit_reach6.beyond) for every image at
q, p <= 211 except the exhaustive p = 11, 13 pass, and the ten Bose and eight Ruzsa images reproduce the first zeros
printed in orbit_reach6.log / orbit_reach9.log (images and values parsed from those logs; 6 / 4 decimals).
Run: python3 -B orbit_reach10.py  (in this directory; refuses -O)
"""

from math import sqrt
from pathlib import Path
import random
import re
import sys
import time

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from orbit_reach4 import random_image as random_image_bose  # noqa: E402  (sets the orbit_reach3 path)
from orbit_reach3 import Target, find_red  # noqa: E402
from orbit_reach8 import Ruzsa, prim_roots, lift, random_image as random_image_ruzsa  # noqa: E402

K_SMALL = 48


def window_profile(el, M, lo):
    """Exact psi_I(x) for x in [lo, 2M] (lo > M): only b, b' > lo - M and a <= 2M - lo occur."""
    top = el[el > lo - M]
    bot = el[el <= 2 * M - lo]
    it, jt = np.triu_indices(len(top), 1)
    ts = top[it] + top[jt] - lo
    L = 2 * M - lo + 1
    prof = np.zeros(L, dtype=np.int64)
    for a in bot.tolist():
        y = ts - a
        y = y[(y >= 0) & (y < L)]
        prof += np.bincount(y, minlength=L)
    return prof


def first_zero(el, M):
    """Exact (x0, X_max, zeros off M+I in [x0, X_max], psi_I(X_max), lo); x0 None if no zero."""
    el = np.sort(el.astype(np.int64))
    inI = np.zeros(2 * M + 2, dtype=bool)
    inI[el] = True
    xmax = int(el[-1] + el[-2] - el[0])
    iu, ju = np.triu_indices(len(el), 1)
    sums = el[iu] + el[ju] - (M + 1)
    # (A) subset lower bound on (M, 2M]: a among the K smallest points
    sub = np.zeros(M, dtype=np.int64)
    for a in el[:K_SMALL].tolist():
        y = sums - a
        y = y[(y >= 0) & (y < M)]
        sub += np.bincount(y, minlength=M)
    xs = np.arange(M + 1, 2 * M + 1)
    off = ~inI[xs - M]
    cand = xs[(sub == 0) & off]
    if len(cand) == 0:
        return None, xmax, 0, None, None
    # (B) exact profile on [lo, 2M], lo = first site the subset bound misses
    lo = int(cand[0])
    prof = window_profile(el, M, lo)
    xt = np.arange(lo, 2 * M + 1)
    offt = ~inI[xt - M]
    assert (prof[xt > xmax] == 0).all()
    pmax = int(prof[xmax - lo]) if xmax >= lo else None
    assert pmax is None or pmax >= 1
    zt = xt[(prof == 0) & offt]
    x0 = int(zt[0]) if len(zt) else None
    nz = int(((prof == 0) & offt & (xt <= xmax)).sum())
    return x0, xmax, nz, pmax, lo


def brute_profile(el, M):
    el = np.sort(el.astype(np.int64))
    iu, ju = np.triu_indices(len(el), 1)
    sums = el[iu] + el[ju]
    cnt = np.zeros(3 * M + 2, dtype=np.int64)
    for a in el:
        cnt += np.bincount(sums - a + M, minlength=3 * M + 2)
    return cnt


def run(el, M, scale, brute=False):
    """Returns (x0, eps0*sqrt(scale), xmax, nz, lo); asserts the brute-force agreement if asked."""
    x0, xmax, nz, pmax, lo = first_zero(el, M)
    if xmax > M:
        assert pmax is None or pmax >= 1
    if brute:
        cnt = brute_profile(el, M)
        inI = np.zeros(2 * M + 2, dtype=bool)
        inI[el] = True
        xs = np.arange(M + 1, 2 * M + 1)
        ps = cnt[xs + M]
        offb = ~inI[xs - M]
        zo = xs[(ps == 0) & offb]
        bx0 = int(zo.min()) if len(zo) else None
        assert bx0 == x0, (bx0, x0)
        if lo is not None:
            assert (cnt[np.arange(lo, 2 * M + 1) + M] == window_profile(np.sort(el), M, lo)).all()
            assert nz == int(((ps == 0) & offb & (xs >= lo) & (xs <= xmax)).sum())
    es = (2 * M - x0) / M * sqrt(scale) if x0 is not None else None
    return x0, es, xmax, nz, lo


def logged_images(name, pat):
    """(prime, unit, shift, first zero x/M) rows parsed from an earlier log."""
    out = []
    for line in (HERE / name).read_text().splitlines():
        m = re.search(pat, line)
        if m:
            out.append((int(m.group(1)), int(m.group(2)), int(m.group(3)), float(m.group(4))))
    return out


def summary(label, rows):
    es = [r[1] for r in rows if r[1] is not None]
    nn = sum(1 for r in rows if r[1] is None)
    s = (f"{label}: {len(rows)} images, eps0*sqrt = min {min(es):.3f} / median {float(np.median(es)):.3f} / "
         f"max {max(es):.3f}" if es else f"{label}: {len(rows)} images")
    if nn:
        s += f"; {nn} images with no zero off M+I in (M, 2M]"
    print(s)
    return es


def main():
    t0 = time.time()
    BOSE = [101, 211, 503, 1009, 2003, 4001]
    RUZ = [101, 211, 503, 1009, 2003]
    NRAND = {101: 100, 211: 100, 503: 40, 1009: 20, 2003: 10, 4001: 4}
    allb, allr = {}, {}
    # --- Bose: identity + the ORBIT_REACH6 image (rng 8536), then NRAND more (rng 85360)
    lg6 = logged_images("orbit_reach6.log",
                        r"q=\s*(\d+) c=(\d+) v=(\d+) .*?first at x/N = ([0-9.]+)")
    assert len(lg6) == 10
    rngB = random.Random(85360)
    print("Bose-Chowla, M = N = q^2 - 1, sites (N, 2N]:")
    for q in BOSE:
        N = q * q - 1
        T = Target("bose", q, find_red("bose", q), 1, 0)
        L = T.elems % N                         # discrete logs (identity image, 0 <-> N)

        def img(c, v):
            r = np.array([(c * int(s) + v) % N for s in L.tolist()], dtype=np.int64)
            return np.where(r == 0, N, r)

        logged = [r for r in lg6 if r[0] == q]
        ims = [(c, v) for _, c, v, _ in logged]
        ims += [random_image_bose(rngB, N) for _ in range(NRAND[q])]
        rows = []
        for i, (c, v) in enumerate(ims):
            r = run(img(c, v), N, q, brute=(q <= 211))
            rows.append(r)
            if i < len(logged):
                lx = logged[i][3]
                assert abs(r[0] / N - lx) < 2e-6, (q, r[0] / N, lx)
                print(f"  q={q} c={c} v={v}: first zero x0 = N+{r[0] - N} = {r[0] / N:.6f} N "
                      f"(eps0 sqrt q = {r[1]:.3f}; = orbit_reach6.log), X_max = N+{r[2] - N}, "
                      f"zeros off N+I in [x0, X_max]: {r[3]}, subset bound misses from N+{r[4] - N}")
        allb[q] = summary(f"  q={q}", rows)
    # --- Ruzsa: identity (least primitive root) + ORBIT_REACH9 image (rng 8537), then more (rng 85370)
    lg9 = logged_images("orbit_reach9.log",
                        r"p=\s*(\d+) g=\d+ u=(\d+) v=(\d+): .*?first 0 off n\+I at x/n = ([0-9.]+)")
    assert len(lg9) == 8
    print("Ruzsa, M = n = p(p-1), sites (n, 2n]:")
    # exhaustive small p: every g, every unit u, every v
    for p in (5, 7, 11, 13):
        n = p * (p - 1)
        rows = []
        for g in prim_roots(p):
            R = Ruzsa(p, g)
            for u in range(1, n):
                if np.gcd(u, n) != 1:
                    continue
                for v in range(n):
                    rows.append(run(lift((u * R.r + v) % n, n), n, p, brute=(p <= 7)))
        allr[p] = summary(f"  p={p} (all g, u, v)", rows)
    rngR = random.Random(85370)
    for p in [17, 19, 23, 29, 31, 37, 41, 43, 47]:
        n = p * (p - 1)
        rows = []
        for g in prim_roots(p):
            R = Ruzsa(p, g)
            rows.append(run(lift(R.r % n, n), n, p, brute=True))
        R = Ruzsa(p, prim_roots(p)[0])
        for _ in range(30):
            u, v = random_image_ruzsa(rngR, n)
            rows.append(run(lift((u * R.r + v) % n, n), n, p, brute=True))
        allr[p] = summary(f"  p={p} (all g + 30 random)", rows)
    for p in RUZ:
        n = p * (p - 1)
        R = Ruzsa(p, prim_roots(p)[0])
        logged = [r for r in lg9 if r[0] == p]
        ims = [(u, v) for _, u, v, _ in logged]
        ims += [random_image_ruzsa(rngR, n) for _ in range(NRAND[p])]
        rows = []
        for i, (u, v) in enumerate(ims):
            r = run(lift((u * R.r + v) % n, n), n, p, brute=(p <= 211))
            rows.append(r)
            if i < len(logged):
                lx = logged[i][3]
                assert abs(r[0] / n - lx) < 6e-5, (p, r[0] / n, lx)   # that log prints 4 decimals
                tag = "= orbit_reach9.log"
                print(f"  p={p} u={u} v={v}: first zero x0 = n+{r[0] - n} = {r[0] / n:.6f} n "
                      f"(eps0 sqrt p = {r[1]:.3f}; {tag}), X_max = n+{r[2] - n}, "
                      f"zeros off n+I in [x0, X_max]: {r[3]}, subset bound misses from n+{r[4] - n}")
        allr[p] = summary(f"  p={p}", rows)
    eb = [e for q in BOSE for e in allb[q]]
    er = [e for p in RUZ for e in allr[p]]
    print(f"Bose q>=101, all {len(eb)} images: eps0*sqrt(q) in [{min(eb):.3f}, {max(eb):.3f}]")
    print(f"Ruzsa p>=101, all {len(er)} images: eps0*sqrt(p) in [{min(er):.3f}, {max(er):.3f}]")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
