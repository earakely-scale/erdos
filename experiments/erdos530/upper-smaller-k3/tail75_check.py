"""Deletion parameters for the Lean plan of 74/75 (ErdosSwarm/Erdos530Gap75/PLAN.md).

80-digit decimal arithmetic, standard library only:  python3 -I tail75_check.py
Checks, for delta = 0.03596, tilt y = 1.0003, K = 2999/500, eta = 1e-9:
  * (31/32)^2 < (1 - delta - eta) (74/75)^2;
  * at m = 2^360 (N >= 2^720) with the two-stage cover count B_m and the refined count:
    max over the three vertices of the per-pair log tail, plus the counts, is negative;
  * at m = 2^256 (N >= 2^512) with the three-pass count: the same with
    counts = outerRate + refined count, outerRate = 1.4012e-9 (upper-smaller-k3 NOTES §4
    bounds the outer transcripts together with the refined pairs by that number, so the
    refined count is charged twice here; this is the form of PairTail75At512 in Plan.lean).
The size bound used is the Lean one, |U| < (1 + 96 lambda) m (graph_size_96).
"""
from decimal import Decimal as D, getcontext
getcontext().prec = 80
ln2 = D(2).ln()
tau = D(1) / 32
K = D(2999) / 500
delta = D(3596) / 10**5
y = D(10003) / 10000
eta = D(1) / 10**9
q = 1 - delta
A = delta + q * y
B = delta**2 + (1 - delta**2) * y
LA, LB = (A * A / B).ln(), (B / A).ln()
lam0 = D(4) / 10**6
lams = K * tau / 96

def run(P, counts_of):
    m = D(2) ** P
    lnm = P * ln2
    f = 64 * m ** (D(-5) / 32)
    d = 52 * m ** (D(-1) / 8)
    Rm = 24 * m ** (D(-5) / 32) * (1 + D(5) / 16 * lnm)
    counts = counts_of(m, lnm) + Rm
    verts = {"a=1+d,nu=1+96lam0": (1 + d, 1 + 96 * lam0),
             "a=1-lam0,nu=1+96lam0": (1 - lam0, 1 + 96 * lam0),
             "a=1-lam*,nu=1+K tau": (1 - lams, 1 + K * tau)}
    worst = None
    for k, (a, nu) in verts.items():
        E = -(1 - tau - f) * y.ln() + a * LA + nu * LB
        print("  %-22s main/m %.6e" % (k, E))
        worst = E if worst is None else max(worst, E)
    tot = worst + counts
    print("  m = 2^%d: counts/m %.6e, worst (main+counts)/m %.6e, times m %.3e" % (P, counts, tot, tot * m))
    assert tot < 0 and tot * m < -D(4).ln()

def two_stage(m, lnm):
    return (2 * (D(3240000) * 32) ** (D(1) / 3) * (2 * lnm) ** (D(4) / 3) * m ** (D(-1) / 3)
            + 2 * lnm / m + 32 * 5 * m ** (D(-1) / 8) * (1 + lnm / 8 - D(32).ln()))

room = (1 - delta - eta) * (D(74) / 75) ** 2 - (D(31) / 32) ** 2
print("(1-delta-eta)(74/75)^2 - (31/32)^2 = %.6e" % room)
assert room > 0
print("two-stage cover, N >= 2^720:")
run(360, two_stage)
print("three-pass cover, N >= 2^512 (outerRate = 1.4012e-9):")
run(256, lambda m, lnm: D("1.4012e-9"))
print("ALL CHECKS PASSED")
