"""REACHIND11 (Erdos #530, BOUND P5p, t-2618b2257d): P-stray loads sigma^P of the active pad layout when
beta in |Lambda| (REACHIND10 section 4 [open]).

Theorem 4 (REACHIND11.md): a P-stray through a pad site v is an index tuple (j1, j2 | j3, j4) of Lemma 6 together
with a "configuration": a (label, site type) for each of the four items, whose residuals balance to -beta*kappa.
With v's item fixed, one index of an opposite-sign item determines the tuple (Lemma 6/7), and one index of the
same-sign partner leaves <= 2 tuples.  Pads of label c occupy a block B_c of need[c] <= T4 indices, so

    load(v) <= W(t_v) = 1/2 * sum over admissible ordered configurations tau through t_v of
                        min(|B_{c3}|, |B_{c4}|, 2|B_{c2}|)          (positions as seen from v's item)

and sigma^P_V <= W* = max_t W(t) <= (T4/2) * C*, C* = max number of admissible ordered configurations.

This script
  1. computes W(t) for every site type t from the labels and block sizes alone;
  2. runs REACHIND10's exact counter (reachind10.count_fast, unchanged) on in-scope cores (active_layout's own
     assertions, (C3-act) hi - lo < beta) with beta = 149 in |Lambda|, T4 = l^2 = 676, and checks that every
     vertex's exact load is <= W(its type), sigma^P_P <= 48, and W* < l^3;
  3. validates the per-type bound against brute force (reachind10.count_brute) on small layouts.

Imports reachind, reachind10 (and through them induced_term) unchanged.  Deterministic; timings on stderr only;
refuses to run without assertions.
"""
import sys
import time
from collections import Counter
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import induced_term as it
from reachind import active_layout
from reachind10 import residual_sets, lam, sites_of, count_fast, count_brute, loads

ELL = 26
BETA = 149


def site_types(labels):
    """(label, k) -> (site sign, residual): k = 0 the centre site, k = 1 the other site (REACHIND10 section 1)."""
    out = {}
    for c in labels:
        out[(c, 0)] = (+1, 0)
        out[(c, 1)] = (-1, c[1]) if c[0] == "R" else (+1, c[1])
    return out


def kappa_of(items, types, beta):
    """items = [(type, item sign)] in order (+, +, -, -).  Returns kappa if the configuration is admissible:
    two sites on each side (side = left iff site sign == item sign) and rho = -beta*kappa, kappa = +-1."""
    L = [types[t][1] for t, g in items if types[t][0] == g]
    R = [types[t][1] for t, g in items if types[t][0] != g]
    if len(L) != 2:
        return None
    rho = sum(L) - sum(R)
    if rho == -beta:
        return 1
    if rho == beta:
        return -1
    return None


def blocks_of(labels, pads, beta):
    """Index block [lo_c, hi_c] of each label's pads; asserts the blocks are consecutive runs of j in label order."""
    sites, _, N = sites_of(labels, pads, beta)
    js = {}
    for v, j, _, _, pid in sites:
        js.setdefault(pid, j)
    out, pid, nxt = {}, 0, 0
    for c in labels:
        jj = [js[pid + i] for i in range(len(pads[c]))]
        assert jj == list(range(nxt, nxt + len(jj))), "pads of a label occupy consecutive indices"
        if jj:
            out[c] = (jj[0], jj[-1])
        pid += len(jj)
        nxt += len(jj)
    assert nxt == N
    return out


def bound_W(labels, pads, beta, use_blocks):
    """W(t) for every site type t, and the configuration count C(t).  With use_blocks, a configuration is kept
    only if the index sums j1 + j2 ("+" items) and j3 + j4 ("-" items) can agree on the label blocks."""
    types = site_types(labels)
    TT = [t for t in types if pads[t[0]]]
    B = {c: len(pads[c]) for c in labels}
    I = blocks_of(labels, pads, beta)

    def ok(p1, p2, m1, m2):
        if not use_blocks:
            return True
        lo = I[p1[0]][0] + I[p2[0]][0], I[m1[0]][0] + I[m2[0]][0]
        hi = I[p1[0]][1] + I[p2[0]][1], I[m1[0]][1] + I[m2[0]][1]
        return max(lo) <= min(hi)

    W, C = {}, {}
    for tv in TT:
        tot2 = 0       # 2 * W, kept integral
        cnt = 0
        for t2, t3, t4 in product(TT, repeat=3):
            # v a "+" item: positions (v, t2 | t3, t4); opposite-sign items t3, t4, same-sign partner t2
            if kappa_of([(tv, 1), (t2, 1), (t3, -1), (t4, -1)], types, beta) is not None and ok(tv, t2, t3, t4):
                tot2 += min(B[t3[0]], B[t4[0]], 2 * B[t2[0]])
                cnt += 1
            # v a "-" item: positions (t2, t3 | v, t4); opposite-sign items t2, t3, same-sign partner t4
            if kappa_of([(t2, 1), (t3, 1), (tv, -1), (t4, -1)], types, beta) is not None and ok(t2, t3, tv, t4):
                tot2 += min(B[t2[0]], B[t3[0]], 2 * B[t4[0]])
                cnt += 1
        W[tv] = tot2 // 2
        C[tv] = cnt
    return W, C


def type_of_sites(labels, pads):
    tof = {}
    for c in labels:
        for pr in pads[c]:
            if c[0] == "R":
                tof[pr[1]], tof[pr[0]] = (c, 0), (c, 1)
            else:
                tof[pr[0]], tof[pr[1]] = (c, 0), (c, 1)
    return tof


def check_core(tag, X, labels, T4, beta, exact="fast"):
    V = max(v for _, v in labels)
    lo, hi = min(min(X), 0), max(max(X), V)
    assert beta > V and hi - lo < beta, "in scope: active_layout assertion and (C3-act)"
    _, _, _, pads, _, _, _ = active_layout(X, labels, T4, ELL ** 8, spacing=beta)
    A, S = residual_sets(labels, pads)
    assert beta in lam(A, S), "beta in |Lambda|"
    W0, C0 = bound_W(labels, pads, beta, use_blocks=False)
    W, C = bound_W(labels, pads, beta, use_blocks=True)
    Wstar, Cstar = max(W.values()), max(C.values())
    W0star, C0star = max(W0.values()), max(C0.values())
    assert Wstar <= W0star <= T4 * C0star // 2 and all(W[t] <= W0[t] for t in W)
    t = time.time()
    fours, nrel, N = count_fast(labels, pads, beta)
    if exact == "brute":
        assert fours == count_brute(labels, pads, beta)
    sp, sv = loads(fours)
    tof = type_of_sites(labels, pads)
    vv = Counter(v for Wset in fours for v in Wset)
    worst_ratio = 0.0
    for v, k in vv.items():
        assert k <= W[tof[v]], (tag, v, k, W[tof[v]])
        worst_ratio = max(worst_ratio, k / W[tof[v]])
    assert sp <= 48
    blocks = [len(pads[c]) for c in labels]
    print(f"  {tag}: labels={labels} A={sorted(A)} S={sorted(S)} blocks={blocks} N={N}")
    print(f"    Theorem 4: C*={C0star} configurations, W*={W0star} (<= T4*C*/2={T4 * C0star // 2})")
    print(f"    with the block filter (Theorem 4'): C*={Cstar}, W*={Wstar}; "
          f"per type W=" + ", ".join(f"{t[0][0]}{t[0][1]}/{t[1]}:{W[t]}" for t in sorted(W) if W[t]))
    print(f"    exact ({exact}): index relations={nrel} P-strays={len(fours)} sigma^P_P={sp} sigma^P_V={sv}; "
          f"every vertex load <= W(type), max load/W = {worst_ratio:.3f}")
    print(f"    [{tag} {time.time() - t:.1f} s]", file=sys.stderr)
    return W0star, Wstar, sv, sp


def main():
    t0 = time.time()
    print("# REACHIND11 (t-2618b2257d): sigma^P of the active pad layout when beta in |Lambda|")
    rows = {name: sorted(s) for name, a, b, s, labels in it.rows()}
    rowlab = {name: labels for name, a, b, s, labels in it.rows()}
    XB, X5 = rows["INDUCED_B"], rows["INDUCED5"]
    print(f"1. in-scope cores with beta = {BETA} in |Lambda|, T4 = l^2 = {ELL ** 2}, l^3 = {ELL ** 3}")
    cores = [
        ("INDUCED_B core, its sums 112, 117 and lengths 37, 112 (37+112 = 149)", XB,
         [("R", 112), ("R", 117), ("T", 37), ("T", 112)]),
        ("INDUCED5 core, lengths 74, 75 (74+75 = 149)", X5, [("T", 74), ("T", 75)]),
        ("INDUCED5 core, lengths 51, 100 (2*100-51 = 149)", X5, [("T", 51), ("T", 100)]),
        ("INDUCED5 core, length 100, sums 50, 99 (100+99-50 = 149, case A,S|A,S)", X5,
         [("T", 100), ("R", 50), ("R", 99)]),
        None,
    ]
    # last core: find a three-sum set with beta in S+S-S-S, small spread allowed by (C3-act)
    for s1 in range(1, 60):
        S3 = [s1, s1 + 37, 112]
        vals = {abs(a + b - c - d) for a, b, c, d in product(S3, repeat=4)}
        if BETA in vals:
            break
    cores[-1] = (f"INDUCED5 core, sums {S3} (S,S|S,S)", X5, [("R", s) for s in S3])
    res = []
    for tag, X, labels in cores:
        res.append(check_core(tag, X, labels, ELL ** 2, BETA))
    for W0star, Wstar, sv, sp in res:
        assert sv <= Wstar <= W0star < ELL ** 3
    print(f"   all {len(res)} cores: sigma^P_V <= W*(4') <= W*(4) < l^3; (W*(4), W*(4'), sigma^P_V) = "
          f"{[(w0, w, s) for w0, w, s, _ in res]}")
    print("2. brute-force validation of the per-type bound (small T4, beta in |Lambda|)")
    for tag, X, labels in cores:
        for T4 in (30, 50):
            check_core(tag + f" T4={T4}", X, labels, T4, BETA, exact="brute")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
