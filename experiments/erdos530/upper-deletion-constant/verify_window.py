"""Independent exact recomputation of the 3,201 uniform window cases used in (12).

Written for the verification task t-8eb59e0c1d.  It imports nothing from the
repository: the row R = 100, s = 48 is typed in from upper-large-deficit/check.py
(only its data), and the bounds are re-derived in VERIFY.md.  Differences from
check.py: the mesh values of g_+, g_-, p are kept as exact rationals over a common
denominator (no floors at 2^20, no "+1" upper entries), the overlap of the two
boundary ramps is shown to vanish instead of being bounded, and the cross sums are
plain exact integer dot products.

The claim checked, for every position t = y_x / lambda >= 0 of a left-half point,
every inverse deficit n = 1/lambda >= 100 and every kappa in [1 - 1/n, 1]:

    A0 > 0   and   A0^2 > (2 + 1/1000) * V_hi,

where A0 <= A - E_0 - s - r g_*  and  V_hi >= V  in the notation of the note, with
allowance r = 1/100.

    python3 -B experiments/erdos530/upper-deletion-constant/verify_window.py
"""
from fractions import Fraction as F
from math import isqrt, lcm
from operator import mul

R, S = 100, 48
BETA = F("0.062")
LEN = [F(x) for x in "50 20 9.25 5.4 2.25".split()]
WT = [F(x) for x in "4.8 10.6 21.5 24.5 45".split()]
RAMP = [F(x) for x in ".965 .94 .915 .905 .89".split()]
MESH = 64
EPS = F(1, 10**5)
HOST = 10**14
SLACK = F(1, 1000)


def g(w):
    j0 = max(1, isqrt(int(w)))
    return min(j - 1 + F(w) / j for j in range(max(1, j0 - 3), j0 + 5))


def run(r, out=print):
    H = max(LEN)
    assert 2 * H <= R                       # so p(u) p(n-u) = 0 for every n >= R
    h = int(H * MESH)
    assert h == H * MESH
    d = [c * (1 + BETA) for c in WT]
    C0 = sum(d)
    C1 = sum(di * l for di, l in zip(d, LEN))
    C2 = sum(di * l * l * (F(1, 6) + (1 - a)**2 / 3) for di, l, a in zip(d, LEN, RAMP))
    gstar = max(g(sum(WT)), g(BETA * sum(WT)))
    assert 19 < gstar <= 20 and C0 <= 120

    def wplus(u):
        return sum(c * max(F(0), 1 - u / l) for c, l in zip(WT, LEN))

    def p(u):
        return sum(di * a * max(F(0), l - u)**2 / (2 * l) for di, a, l in zip(d, RAMP, LEN))

    gp = [g(wplus(F(j, MESH))) for j in range(h + 1)]
    gm = [g(BETA * wplus(F(j, MESH))) for j in range(h + 1)]
    pv = [p(F(j, MESH)) for j in range(h + 1)]
    assert gp[h] == gm[h] == pv[h] == 0
    assert all(x >= y for seq in (gp, gm, pv) for x, y in zip(seq, seq[1:]))   # nonincreasing
    Dg = lcm(*[x.denominator for x in gp + gm])
    Dp = lcm(*[x.denominator for x in pv])
    GP = [int(x * Dg) for x in gp]
    GM = [int(x * Dg) for x in gm]
    PV = [int(x * Dp) for x in pv] + [0] * (h + 3)

    Vstar = 4 * gstar + 2 * pv[0] / S
    E0 = Vstar * (2 * EPS**2 + 3 * EPS) + C0 / (2 * S * HOST)
    k_lo = 1 - F(1, R)
    cost = (C1 + C2) / S                    # (1-k^2)/(2 lambda) <= 1 and k <= 1
    factor = 2 + SLACK                      # >= 2 - lambda + 10^-3

    # prefix sums in units 1/(MESH*Dg) and 1/(MESH*Dg^2)
    fwd_lo = sum(GP[1:])                    # right endpoints: lower sum of g_+ on [0,H]
    fwd_sq = sum(x * x for x in GP[:h])     # left endpoints: upper sum of g_+^2
    bm_lo = [0]
    for j in range(1, h + 1):
        bm_lo.append(bm_lo[-1] + GM[j])     # lower sum of g_- on [0, j/MESH]
    bm_sq = [0]
    for j in range(h):
        bm_sq.append(bm_sq[-1] + GM[j] * GM[j])   # upper sum of g_-^2 on [0, (j+1)/MESH]
    P2 = F(2 * sum(x * x for x in PV[:h]), MESH * Dp * Dp)   # 2 int_0^H p^2, upper sum

    worst = None
    for i in range(h + 1):
        far = i == h                        # the case t >= H
        b_lo, b_hi = min(h, i), min(h, i + 1)
        I_lo = F(fwd_lo + bm_lo[b_lo], MESH * Dg)
        I2_hi = F(fwd_sq + bm_sq[b_hi], MESH * Dg * Dg)
        if far:
            J_lo = F(0)
        else:
            cross = sum(map(mul, GP[1:h + 1], PV[i + 2:i + 2 + h]))
            cross += sum(map(mul, GM[1:b_lo + 1], PV[i + 1:i + 1 - b_lo:-1]))
            J_lo = F(cross, MESH * Dg * Dp)
        V_hi = I2_hi + P2 / S**2 - 2 * k_lo * J_lo / S
        A0 = k_lo * I_lo - cost - S - r * gstar - E0
        assert A0 > 0 and V_hi >= 0, (i, float(A0))
        margin = A0 * A0 - factor * V_hi
        assert margin > 0, (i, float(margin))
        if worst is None or margin < worst[0]:
            worst = (margin, i, A0, V_hi)
    margin, cell, A0, V_hi = worst
    out(f"uniform row R={R}, s={S}, allowance r={r}: all {h + 1} cases pass; g*={gstar} "
        f"C0={float(C0):.4f} C1={float(C1):.4f} C2={float(C2):.4f} E0={float(E0):.6f}; "
        f"least squared margin {float(margin):.6f} (floor {int(margin * 1000)}/1000) at cell {cell}, "
        f"where A0={float(A0):.6f}, V_hi={float(V_hi):.6f}")
    return margin, cell


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    m_old, c_old = run(F(1, 10**4))         # the accepted K = 96 certificate, for comparison
    m_new, c_new = run(F(1, 100))           # the allowance used in (12)
    assert m_new >= F(51034, 1000) and c_new == 0
    assert m_old >= F(66253, 1000)
    # negative control: the test is not vacuous, a ten times larger allowance fails
    try:
        run(F(1, 10), out=lambda line: None)
    except AssertionError as err:
        print(f"negative control: allowance r=1/10 fails as it should, at cell {err.args[0][0]} "
              f"(squared margin {err.args[0][1]:.3f})")
    else:
        raise RuntimeError("negative control passed unexpectedly")
    print("verify_window: all checks passed")
