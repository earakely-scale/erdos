"""REACHIND14 (Erdos #530, BOUND P5s, t-2ead8177fd): a residue-aware P-stray count closing REACHIND11's 10-32x gap
(REACHIND11 section 1 [open]).

Theorem 5 (REACHIND14.md): for a pad site v of type t_v at Erdos-Turan index j_v,

    load(v) = W'(v) = 1/4 * sum over admissible ordered configurations tau through t_v of R_tau(j_v),

where R_tau(j1) counts index triples (j2, j3, j4) in the label blocks (B_{c2}, B_{c3}, B_{c4}) with
j1 + j2 = j3 + j4 and the exact residue condition r1 + r2 - r3 - r4 = kappa(tau) (r_j = j^2 mod p), i.e. the
index solutions of Lemma 6 with e-pattern kappa.  W'(t) = max_{j in B_c} W'(.) bounds every vertex of type t, and
sigma^P_V <= W'* = max_t W'(t) <= W*(Theorem 4').

The script
  1. computes R_tau(j) for every configuration and every index of the block, from the labels, blocks and p alone;
  2. asserts on REACHIND11's five cores (T4 = 676) that 4*load(v) = sum_tau R_tau(j_v) for every pad site (so
     sigma^P_V = W'*), and the halved Theorem 4': 2*load(v) <= W(t_v);
  3. splits the gap W*/W'* into three exact factors at the worst index (hyperbola: j4 in B_{c4}; line: j2 in
     B_{c2}; residue: exact r-sum = kappa rather than kappa mod p);
  4. repeats 2. at T4 in {30, 50} with count_brute.

Imports reachind, reachind10, reachind11 (and through them induced_term) unchanged.  Deterministic; timings on
stderr only; refuses to run without assertions.
"""
import sys
import time
from collections import Counter
from itertools import product
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reachind import active_layout
from reachind10 import sites_of, count_fast, count_brute, loads
import reachind11 as r11

ELL, BETA = r11.ELL, r11.BETA


def configs(labels, pads, beta):
    """For each type tv: the admissible ordered configurations of Theorem 4' as (role key, min-term), where the
    role key (c_partner, c_opp1, c_opp2, kappa') is seen from v's item placed first with pattern
    e_v + e_partner - e_opp1 - e_opp2 = kappa'."""
    types = r11.site_types(labels)
    TT = [t for t in types if pads[t[0]]]
    B = {c: len(pads[c]) for c in labels}
    I = r11.blocks_of(labels, pads, beta)

    def ok(p1, p2, m1, m2):
        lo = I[p1[0]][0] + I[p2[0]][0], I[m1[0]][0] + I[m2[0]][0]
        hi = I[p1[0]][1] + I[p2[0]][1], I[m1[0]][1] + I[m2[0]][1]
        return max(lo) <= min(hi)

    out = {}
    for tv in TT:
        lst = []
        for t2, t3, t4 in product(TT, repeat=3):
            k = r11.kappa_of([(tv, 1), (t2, 1), (t3, -1), (t4, -1)], types, beta)
            if k is not None and ok(tv, t2, t3, t4):
                lst.append(((t2[0], t3[0], t4[0], k, t2 == tv, t3 == t4), min(B[t3[0]], B[t4[0]], 2 * B[t2[0]])))
            k = r11.kappa_of([(t2, 1), (t3, 1), (tv, -1), (t4, -1)], types, beta)
            if k is not None and ok(t2, t3, tv, t4):
                # v is a "-" item: e_v + e_4 - e_2 - e_3 = -kappa
                lst.append(((t4[0], t2[0], t3[0], -k, t4 == tv, t2 == t3), min(B[t2[0]], B[t3[0]], 2 * B[t4[0]])))
        out[tv] = lst
    return out, I


def R_counts(c1, key, I, p, N):
    """For every j1 in B_{c1}: (hyperbola, line, exact) counts over j3 in B_{c3}:
    hyperbola = #{j4 := j1 - kappa/(2(j1-j3)) mod p lies in B_{c4}}, line = also j2 = j3+j4-j1 in B_{c2},
    exact = also r1+r2-r3-r4 = kappa exactly and no site repeated (R_tau(j1)); degenerate = exact-residue tuples
    that repeat a site (j2 = j1 with t2 = t_v, or j3 = j4 with t3 = t4), which are not four-sets."""
    c2, c3, c4, kap, same12, same34 = key
    lo1, hi1 = I[c1]
    j3 = np.arange(I[c3][0], I[c3][1] + 1, dtype=np.int64)
    inv = np.zeros(p, dtype=np.int64)
    for d in range(1, p):
        inv[d] = kap * pow(2 * d, -1, p) % p
    r = np.array([j * j % p for j in range(N)], dtype=np.int64)
    res = {}
    for j1 in range(lo1, hi1 + 1):
        d = (j1 - j3) % p
        m = d != 0
        jj3 = j3[m]
        x = inv[d[m]]
        j4 = (j1 - x) % p
        h = (j4 >= I[c4][0]) & (j4 <= I[c4][1])
        jj3, j4 = jj3[h], j4[h]
        j2 = jj3 + j4 - j1
        ln = (j2 >= I[c2][0]) & (j2 <= I[c2][1])
        jj3, j4, j2 = jj3[ln], j4[ln], j2[ln]
        ex = (r[j1] + r[j2] - r[jj3] - r[j4]) == kap
        # mod p the relation holds automatically (Lemma 6)
        assert np.all((r[j1] + r[j2] - r[jj3] - r[j4] - kap) % p == 0)
        deg = ex & ((same12 & (j2 == j1)) | (same34 & (jj3 == j4)))
        res[j1] = (int(h.sum()), int(ln.sum()), int(ex.sum() - deg.sum()), int(deg.sum()))
    return res


def check_core(tag, X, labels, T4, beta, exact="fast"):
    _, _, _, pads, _, _, _ = active_layout(X, labels, T4, ELL ** 8, spacing=beta)
    W, _ = r11.bound_W(labels, pads, beta, use_blocks=True)
    Wstar = max(W.values())
    S, p, N = sites_of(labels, pads, beta)
    jof = {s[0]: s[1] for s in S}
    cf, I = configs(labels, pads, beta)
    cache = {}
    Wp = {}          # type -> {j: 4 * W'(j)}
    degen = {}       # type -> number of degenerate tuples over the block
    split = {}       # type -> (sum of min-terms, hyperbola, line, exact) at the worst j
    for tv, lst in cf.items():
        assert sum(m for _, m in lst) // 2 == W[tv], "same configuration set as REACHIND11 Theorem 4'"
        tot = Counter()
        hyp, lin, dg = Counter(), Counter(), Counter()
        for key, _ in lst:
            ck = (tv[0], key)
            if ck not in cache:
                cache[ck] = R_counts(tv[0], key, I, p, N)
            for j, (a, b, c, g) in cache[ck].items():
                tot[j] += c
                dg[j] += g
                hyp[j] += a
                lin[j] += b
        Wp[tv] = tot
        jw = max(range(I[tv[0]][0], I[tv[0]][1] + 1), key=lambda j: (tot[j], -j))
        split[tv] = (sum(m for _, m in lst), hyp[jw], lin[jw], tot[jw])
        degen[tv] = sum(dg.values())
    for t in Wp:
        bad4 = [(j, v) for j, v in Wp[t].items() if v % 4]; assert not bad4, (tag, t, bad4[:5], len(bad4))
    Wpt = {t: max(v.values(), default=0) // 4 for t, v in Wp.items()}
    Wpstar = max(Wpt.values(), default=0)
    t = time.time()
    fours, _, _ = count_fast(labels, pads, beta)
    if exact == "brute":
        assert fours == count_brute(labels, pads, beta)
    sp, sv = loads(fours)
    tof = r11.type_of_sites(labels, pads)
    vv = Counter(v for Q in fours for v in Q)
    for s in S:
        v = s[0]
        k = vv.get(v, 0)
        assert 4 * k == Wp[tof[v]][jof[v]], (tag, v, k, Wp[tof[v]][jof[v]])   # Theorem 5 identity, D(v) = 0
        assert 2 * k <= W[tof[v]], "halved Theorem 4'"
    assert sv == Wpstar and 2 * Wpstar <= Wstar
    tw = max(W, key=lambda t: (W[t], t)) if W else None
    print(f"  {tag}: N={N} p={p} blocks={[len(pads[c]) for c in labels]}")
    print(f"    W*(Thm 4')={Wstar}  W'*(Thm 5)={Wpstar}  sigma^P_V={sv}  "
          f"W*/sigma={Wstar / sv if sv else float('nan'):.1f}  (W*/2)/sigma={Wstar / 2 / sv if sv else float('nan'):.1f}")
    print(f"    per type W'=" + ", ".join(f"{t[0][0]}{t[0][1]}/{t[1]}:{Wpt[t]}" for t in sorted(Wpt) if Wpt[t]))
    if tw is not None:
        m, a, b, c = split[tw]
        print(f"    gap split at type {tw[0][0]}{tw[0][1]}/{tw[1]}, worst index, sums over tau: "
              f"min-terms (= 2W(t))={m} -> hyperbola j4 in B4: {a} -> line j2 in B2: {b} -> exact residue: {c}")
    print(f"    every one of the {len(S)} pad sites: 4*load(v) = sum_tau R_tau(j_v); "
          f"degenerate tuples dropped: {sum(degen.values())}; sigma^P_V = W'* = {Wpstar}; halved W*/2 = {Wstar // 2}")
    print(f"    [{tag} {time.time() - t:.1f} s]", file=sys.stderr)
    return Wstar, Wpstar, sv


def main():
    t0 = time.time()
    print("# REACHIND14 (t-2ead8177fd): residue-aware P-stray count for the active pad layout, beta in |Lambda|")
    import induced_term as it
    rows = {name: sorted(s) for name, a, b, s, labels in it.rows()}
    XB, X5 = rows["INDUCED_B"], rows["INDUCED5"]
    cores = [
        ("INDUCED_B; R112 R117 T37 T112", XB, [("R", 112), ("R", 117), ("T", 37), ("T", 112)]),
        ("INDUCED5; T74 T75", X5, [("T", 74), ("T", 75)]),
        ("INDUCED5; T51 T100", X5, [("T", 51), ("T", 100)]),
        ("INDUCED5; T100 R50 R99", X5, [("T", 100), ("R", 50), ("R", 99)]),
        ("INDUCED5; R19 R56 R112", X5, [("R", 19), ("R", 56), ("R", 112)]),
    ]
    print(f"1. REACHIND11's five cores, beta = {BETA}, T4 = l^2 = {ELL ** 2}")
    res = [check_core(tag, X, labels, ELL ** 2, BETA) for tag, X, labels in cores]
    for Wstar, Wpstar, sv in res:
        assert sv == Wpstar <= 3 * sv
    print(f"   (W*, W'*, sigma^P_V) = {res}; W'* = sigma^P_V (factor 1 <= 3) on all five cores")
    print("2. brute-force validation (T4 = 30, 50)")
    for tag, X, labels in cores:
        for T4 in (30, 50):
            check_core(tag + f" T4={T4}", X, labels, T4, BETA, exact="brute")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
