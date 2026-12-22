"""MOBTERM part 2: (T2'), (T3), (T4) on the five terminal graphs of mobterm.py.

mobterm.py asserts that each terminal graph is G = (U, E) with U = C minus the 8 recorded sites and
E = E(G[X]) + the pad pairs. This script rebuilds U and E with mobterm.build (no refinement run), and checks:
  (T3) multiplicities: for every sum s (difference d > 0) let r be the number of NON-edge pairs of U with that
       sum (difference).  An independent S has at most 2r + 1 ordered representations a + b = s (both orders,
       plus the diagonal a = b) and at most r representations a - b = d > 0.  Asserted: 2 r_sum + 1 <= J and
       r_diff <= J, with J = 12 w^4 = 12 L^2.
  (T3) excess V_S <= C(|U|, 2) <= V = 4 Q4, and (T4) |U|^2 <= D (discard all incidences), (T2') |U|^2 <= 1040 w^25,
       with w = m^(1/16) = L^(1/2): these hold by size alone and are asserted as integer inequalities.
Run: python3 -B mobterm_t3.py > mobterm_t3.log   (stdlib; deterministic)
"""
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
if not __debug__:
    raise RuntimeError("run with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mobterm
import ep2
from reach_fastrefine import thresholds

print("# MOBTERM part 2: (T2'), (T3), (T4) on mobterm.py's terminal graphs")
for k, table, L in ((3, "final", 7), (5, "final", 7), (3, "ordinary", 12), (5, "ordinary", 26), (7, "final", 8)):
    adj, idx, closure, place, paths, sites, S, Dl, tries = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    X = sorted(sites)
    delta, D = S[1], Dl[1]
    T4 = thresholds(L, table)[3]
    C, I, rec, pads, cls, shift, dummy = mobterm.build(X, delta, D, T4, L)
    U = sorted(set(C) - set(I))
    assert len(set(a + b for a, b in combinations(I, 2)) | {2 * a for a in I}) == 36 and len(set(b - a for a, b in combinations(I, 2))) == 28  # I is Sidon
    E = {frozenset((u, v)) for u, v in combinations(X, 2) if mobterm.relation(u, v, delta, D)}
    E |= {frozenset(pr) for c in pads for pr in pads[c]}
    rs, rd = Counter(), Counter()
    for a, b in combinations(U, 2):
        if frozenset((a, b)) not in E:
            rs[a + b] += 1
            rd[b - a] += 1
    ms, md = max(rs.values()), max(rd.values())
    m, n0 = L ** 8, 24 * L ** 8
    J = 12 * L * L                      # 12 w^4 with w^4 = m^(1/4) = L^2
    Q4 = n0 * L ** 3
    n = len(U)
    assert 2 * ms + 1 <= J and md <= J, (k, table, L, ms, md, J)
    assert n * (n - 1) // 2 <= 4 * Q4                       # V_S <= C(|S|,2) <= V
    # (T4): D/M >= 96 A^3 w^-4 = 96*24^3/L^2, so D >= 96*24^3*L^14 >= |U|^2 incidences
    assert 96 * 24 ** 3 * L ** 14 >= n * n
    # (T2'): ordered progressions v + w = 2a on U number at most |U|^2 <= 1040 w^25, w^2 = L
    assert (n * n) ** 2 <= 1040 ** 2 * L ** 25
    print(f"k={k} {table} L={L}: |U|={n}; max non-edge sum mult {ms}, max non-edge diff mult {md}; "
          f"2*{ms}+1 and {md} <= J={J}; C(|U|,2)={n * (n - 1) // 2} <= V=4Q4={4 * Q4}; |U|^2={n * n} <= D, <= 1040 w^25")
print("ALL CHECKS PASSED")
