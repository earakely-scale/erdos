"""Exact checks for ORBIT_REACH2.md (Erdős #530 BOUND P8h, t-6b1de4cc69).

Loads psi_I(x) of ORBIT_WINDOW's L = 6 host sites against a dense Erdős–Turán
target I_ET (|I_ET|/m ~ 1/sqrt 2), for several translates of the host, compared
with the survival allowances of REACHDENSE §1 at both stages.  Imports
orbit_reach, reachdense and reach_fastrefine unchanged.
"""

from math import isqrt
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "upper-marginal-sharp" / "terminal"))

from orbit_reach import orbit_host  # noqa: E402
from reachdense import ErdosTuran, brute_check, is_prime  # noqa: E402
from reach_fastrefine import thresholds  # noqa: E402


def iroot_ceil(n, k):
    r = round(n ** (1.0 / k))
    while r**k < n:
        r += 1
    while r > 1 and (r - 1) ** k >= n:
        r -= 1
    return r


def main():
    t0 = time.time()
    for p in (5, 7, 13):
        brute_check(p)
    print("psi formula matches brute force on Erdos-Turan sets p = 5, 7, 13 (reachdense.brute_check)")
    level = 6
    m, host, target, lower, padding, marked, cutoff = orbit_host(level)
    M = m * m
    P = len(lower)
    ell = iroot_ceil(m, 4)
    assert ell == level**2
    print(f"L={level} m={m} M={M} ell={ell} |host|={len(host)} P={P} middle sites={len(padding)}")
    assert len(padding) == 2 * P

    # survival allowances (REACHDENSE (S)): T5 + 15|F| + 3 T1 - 4 with |F| <= 12|C|/level
    n0 = (6 * iroot_ceil(m**9, 8))  # upper bound for 6 m^{9/8} (ceil), the first-container size
    T1o, _, _, _, T5o = thresholds(ell, "ordinary")
    T1f, _, _, _, T5f = thresholds(level, "final")
    Fo = 12 * n0 // ell
    Ff = 12 * 4 * m // level
    Ao = T5o + 15 * Fo + 3 * T1o - 4
    Af = T5f + 15 * Ff + 3 * T1f - 4
    print(f"ordinary: T5={T5o} |F|<={Fo} allowance={Ao}")
    print(f"final:    T5={T5f} |F|<={Ff} allowance={Af}")

    # (R4) at this row: k0 with C(k0,2) < 4m(l^3/4 + l^2 + l/2), plus 72 m^{7/8}
    rhs = 4 * m * (ell**3 // 4 + ell**2 + ell // 2 + 1)
    k0 = 1
    while k0 * (k0 - 1) // 2 < rhs:
        k0 += 1
    slack = k0 + 72 * iroot_ceil(m**7, 8)
    print(f"(R4) bound k0+72m^(7/8) <= {slack} vs P={P}: R4 {'non-vacuous' if slack < P else 'vacuous'} at this row")

    p = isqrt(M // 2)
    while not is_prime(p):
        p -= 1
    et = ErdosTuran(p)
    members = set(et.elems.tolist())
    print(f"I_ET: p={p} |I_ET|={p} |I_ET|/m={p / m:.4f} ceil(4m/5)={-(-4 * m // 5)}")

    span = max(host) - min(host)
    room = M - max(host)
    shifts = [0] + [room * k // 4 for k in range(1, 5)]
    for t in shifts:
        mids = sorted(x + t for x in padding)
        inside = [x for x in mids if x in members]
        psis = [et.psi(x) for x in mids if x not in members]
        both = sum(1 for a in lower if a + t in members and a + t + 1 in members)
        assert both <= 1  # I_ET is Sidon: at most one unit pair
        lo, hi = min(psis), max(psis)
        mean = sum(psis) / len(psis)
        above_o = sum(1 for v in psis if v > T5o)
        above_A = sum(1 for v in psis if v > Ao)
        print(f"shift t={t}: middle sites in I_ET={len(inside)}, psi over the other {len(psis)}: "
              f"min={lo} max={hi} mean={mean:.1f}; above ordinary T5: {above_o}; above ordinary allowance: {above_A}; "
              f"above final allowance: {sum(1 for v in psis if v > Af)}; min psi/m={lo / m:.4f}")
    print(f"host span={span} (span/M={span / M:.4f}), room for translates={room}")
    print(f"ALL CHECKS PASSED  ({'%.0f' % (time.time() - t0)} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
