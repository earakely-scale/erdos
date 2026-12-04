"""Integer model of the Lean statement `GridCertificate` (Erdős #530, 102/103 plan, brief 7b).

Row R = 32 of ../upper-new-cover/check.py.  For each centre i in 0..384 the charges of
check.py (multiples of 2^-32, proposed by NumPy/SciPy there) are clamped at zero and written
in units of 1/(125 * 2^BITS); everything after that is exact integer arithmetic, arranged as
the Lean test will do it:

  P_j(x) = 17 * sum_j' max(0, 168 - |j - j'|) x_j' + 225792 * x_j   ( = 29400 * (G x)_j ),
  level  L <= P_j(A + s e_i)            for all j   (s z = s W branch),
         L <= P_j(A + (s/2) e_i) + C2   for all j   (s z = s (W/2 + c) branch),
  energy EN = sum_j A_j P_j(A),
  overlap OV >= sum_j A_j v_|j-i| E_(+-(j-k))  for every k and both orientations,
  final   an integer inequality equivalent to the last line of `GridCertificate`.

`python3 model.py` prints the least margin over the 385 centres for the variants tried.
"""
import importlib.util
import os
import sys
from fractions import Fraction as Q

import numpy as np
from scipy.linalg import cho_factor, cho_solve, toeplitz

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "cover_check", os.path.join(HERE, "..", "upper-new-cover", "check.py"))
cover = importlib.util.module_from_spec(spec)
sys.modules["cover_check"] = cover
spec.loader.exec_module(cover)

N = 769
SPAN = 168
S = Q(9749, 1000)
C = Q(13, 1000)
HEIGHTS = (1000, 825, 665, 515, 390, 275, 175, 85, 5, 0)


def node(m):
    """12000 * profile(m / 24)."""
    q, r = divmod(m, 12)
    if q >= 9:
        return 0
    return HEIGHTS[q] * (12 - r) + HEIGHTS[q + 1] * r


ENV = [node(max(0, n - 2)) for n in range(110)]          # 12000 * envelope(n), n = 0..109
ENV2 = sum(e * e for e in ENV)


def v_int(d):
    """588000 * vGrid(d) for d >= 0."""
    return min(7644, 170 * max(0, 169 - max(d, 1)))


def float_charges():
    """check.py's charges for row R = 32: one list of integers (units 2^-32) per centre."""
    row = [r for r in cover.ROWS if r.R == 32][0]
    weights = [(1 - row.beta) * row.mesh * max(0, SPAN - d) / SPAN**2 for d in range(N)]
    weights[0] += row.beta * row.mesh
    scores = [row.s * min(w, w / 2 + row.c) for w in weights]
    factor = cho_factor(toeplitz(np.asarray(weights, dtype=float)), lower=True)
    one = cho_solve(factor, np.ones(N))
    tangent = cho_solve(factor, np.eye(N)) - np.outer(one, one) / one.sum()
    positions = np.arange(N)
    fs = np.asarray(scores, dtype=float)
    return [cover.rounded_charges(positions, fs, i, factor, one, tangent, row.R - 1)
            for i in range((N - 1) // 2 + 1)]


def pot(x):
    """P_j(x) for j = 0..768."""
    return cover.tent_product(x, SPAN, 17, 225792)


def certificate(i, A, bits, crude):
    """The integers (L, EN, OV) the Lean test would use at centre i, and the exact margin."""
    unit = 125 * 2**bits
    s_units = S * unit
    assert s_units.denominator == 1 and (s_units / 2).denominator == 1
    hat = list(A); hat[i] += int(s_units)
    chk = list(A); chk[i] += int(s_units / 2)
    c2 = (S * C * 29400 * unit).__floor__()
    L = min(min(pot(hat)), min(p + c2 for p in pot(chk)))
    EN = sum(a * p for a, p in zip(A, pot(A)))
    if crude:
        local = [(A[j] * 7644 if abs(j - i) <= 168 else 0) for j in range(N)]
    else:
        local = [A[j] * v_int(abs(j - i)) for j in range(N)]
    p = np.array(local, dtype=object)
    e = np.array(ENV, dtype=object)
    OV = int(max(np.convolve(p, e).max(), np.convolve(p, e[::-1]).max()))
    dn = 29400 * unit
    level = Q(L, dn)
    energy = Q(EN, dn * unit)
    overlap = Q(OV, unit * 588000 * 12000)
    psi = Q(node(i), 12000)
    margin = (2 * (31 - Q(1, 10**5)) * level + 2 * C * S**2 * psi
              - (32 + 2 * C * S**2 + Q(14, 1000) + energy + 2 * S * overlap
                 + S**2 * C**2 * Q(ENV2, 12000**2) / Q(192, 25)))
    return L, EN, OV, margin


def convert(raw, bits):
    """Clamp check.py's charges at zero and round them to units of 1/(125 * 2^bits)."""
    out = []
    for a in raw:
        a = max(a, 0)
        out.append(a * 125 if bits == 32 else (a * 125 + 2**(31 - bits)) >> (32 - bits))
    return out


if __name__ == "__main__":
    raw = float_charges()
    print("negative charges:", sum(1 for r in raw for a in r if a < 0),
          "least", min(min(r) for r in raw), "largest", max(max(r) for r in raw), flush=True)
    for bits, crude in ((32, False), (32, True), (24, False), (20, False), (16, False)):
        worst = min((certificate(i, convert(r, bits), bits, crude)[3], i)
                    for i, r in enumerate(raw))
        print(f"bits={bits} crude={crude}: least margin {float(worst[0]):.6f} at centre {worst[1]}",
              flush=True)
