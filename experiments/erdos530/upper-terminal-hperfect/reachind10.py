"""REACHIND10 (Erdos #530, BOUND P5n, t-cf1dc2a04d): the +-1 near-relations sigma^P of REACHIND9 section 4
(active pad layout, reachind.active_layout, spacing beta = 149).

  1. Theorem 3's residual criterion from the labels alone: the residual of a (2,2) P-stray lies in
     Lambda = (A+A-A-A) u (S+S-S-S) u (A+S-A-S), A = {0} u {lengths with pads}, S = {sums with pads}.
     If beta not in |Lambda| then sigma^P_P = sigma^P_V = 0.  Evaluated on REACHIND2's two active rows and on
     the 89 REACHIND6 sweep cores under the active layout at l = 26.
  2. An exact counter of P-strays through the Erdos-Turan index structure (Lemma 6: e1+e2-e3-e4 = +-1 iff
     j1+j2 = j3+j4 and 2(j1-j3)(j1-j4) = +-1 mod p with the exact residue condition), O(N^2), run on every
     core where the criterion does not apply.
  3. Validation of the counter against brute force on small layouts with a spacing chosen inside Lambda
     (so that sigma^P > 0 really occurs), and against reachind2.check_row (unchanged) on the two active rows
     via reachind9's logged measurement (sigma^P = 0).

Imports reachind, induced_term, induced_b, induced5, reach_fastrefine unchanged.  Deterministic; timing on
stderr only; refuses to run without assertions.
"""
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import induced_term as it
import induced_b
import induced5
from reachind import active_layout

ELL = 26


def residual_sets(labels, pads):
    A = {0} | {c[1] for c in labels if c[0] == "T" and pads[c]}
    S = {c[1] for c in labels if c[0] == "R" and pads[c]}
    return A, S


def lam(A, S):
    """|rho| values of the three type-balanced (2,2) cases."""
    out = set()
    for X1, X2 in ((A, A), (S, S), (A, S)):
        for u1, u2, u3, u4 in product(X1, X2, X1, X2):
            out.add(abs(u1 + u2 - u3 - u4))
    return out


def sites_of(labels, pads, beta):
    """Every pad site as (value, j, sign, residual, pad id); sign +1 = P+, -1 = P-."""
    cen = sorted((p[1] if c[0] == "R" else p[0]) for c in labels for p in pads[c])
    es = [t // beta for t in cen]
    # centres are beta*(h+e), e in E; recover h and E: h = max e, so t/beta ranges over h+e
    # the smallest e is 1 (j = 0), hence h = t_min/beta - 1
    h = es[0] - 1
    E = [x - h for x in es]
    assert E[-1] == h
    N = len(E)
    p = N
    while any(p % q == 0 for q in range(2, int(p ** 0.5) + 1)) or p < 2:
        p += 1
    jof = {}
    for x in E:
        j, r = divmod(x - 1, 2 * p)
        assert r == j * j % p
        jof[x] = j
    S = []
    pid = 0
    for c in labels:
        for pr in pads[c]:
            if c[0] == "R":
                t = pr[1]
                e = t // beta - h
                S.append((t, jof[e], +1, 0, pid))
                S.append((pr[0], jof[e], -1, c[1], pid))
            else:
                t = pr[0]
                e = t // beta - h
                S.append((t, jof[e], +1, 0, pid))
                S.append((pr[1], jof[e], +1, c[1], pid))
            pid += 1
    return S, p, N


def count_fast(labels, pads, beta):
    """sigma^P via Lemma 6: enumerate index relations, then the (2,2) site patterns with rho = -beta*kappa."""
    S, p, N = sites_of(labels, pads, beta)
    byj = defaultdict(list)
    for s in S:
        byj[s[1]].append(s)
    r = [j * j % p for j in range(N)]
    inv = {}
    rels = set()   # (j1, j2, j3, j4, kappa): e1+e2-e3-e4 = kappa, unordered within {1,2} and {3,4}
    for j1 in range(N):
        for j3 in range(N):
            d = (j1 - j3) % p
            if d == 0:
                continue
            for kap in (1, -1):
                # 2(j1-j3)(j1-j4) = kap mod p
                x = kap * pow(2 * d, -1, p) % p   # = j1 - j4 mod p
                j4 = (j1 - x) % p
                if j4 >= N:
                    continue
                j2 = j3 + j4 - j1
                if not 0 <= j2 < N:
                    continue
                if r[j1] + r[j2] - r[j3] - r[j4] != kap:
                    continue
                a, b = sorted((j1, j2))
                c, dd = sorted((j3, j4))
                rels.add((a, b, c, dd, kap))
    found = set()
    for a, b, c, d, kap in rels:
        # "+" items: indices a, b; "-" items: c, d.  A "+" item is P+ on the left or P- on the right.
        for sa, sb, sc, sd in product(byj[a], byj[b], byj[c], byj[d]):
            items = [(sa, 1), (sb, 1), (sc, -1), (sd, -1)]
            # side: left iff site sign == item sign
            L = [s for s, g in items if s[2] == g]
            R = [s for s, g in items if s[2] != g]
            if len(L) != 2:
                continue
            ids = {s[0] for s in L} | {s[0] for s in R}
            if len(ids) != 4:
                continue
            if L[0][0] + L[1][0] != R[0][0] + R[1][0]:
                continue
            assert L[0][3] + L[1][3] - R[0][3] - R[1][3] == -beta * kap
            found.add(frozenset(ids))
    return found, len(rels), N


def loads(fours):
    pv, vv = Counter(), Counter()
    for W in fours:
        for v in W:
            vv[v] += 1
        for pr in combinations(sorted(W), 2):
            pv[pr] += 1
    return max(pv.values(), default=0), max(vv.values(), default=0)


def count_brute(labels, pads, beta):
    """All four-sets of pad sites with y1+y2 = y3+y4 whose signed centre sum is +-1 (Lemma 5's P-strays)."""
    S, _, _ = sites_of(labels, pads, beta)
    info = {s[0]: s for s in S}
    vals = sorted(info)
    sums = defaultdict(list)
    for u, v in combinations(vals, 2):
        sums[u + v].append((u, v))
    found = set()
    cen = {v: (info[v][0] - info[v][3]) // beta for v in vals}  # signed centre index +-(h+e)
    for lst in sums.values():
        for (u, v), (w, z) in combinations(lst, 2):
            if len({u, v, w, z}) < 4:
                continue
            kap = cen[u] + cen[v] - cen[w] - cen[z]
            if abs(kap) == 1:
                found.add(frozenset((u, v, w, z)))
    return found


def sweep():
    for a in range(5, 22, 2):
        for b in range(a, 22, 2):
            s, sums, lens = induced_b.realization(a, b)
            yield f"INDUCED_B F({a},{b})", sorted(s), [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])]
            if b >= 7:
                s5, lens5 = induced5.realization(a, b)
                yield f"INDUCED5 F({a},{b})", sorted(s5), [("T", d) for d in lens5]


def analyse(tag, X, labels, beta=149, T4=ELL ** 2, M=ELL ** 8, exact=True):
    V = max(v for _, v in labels)
    lo, hi = min(min(X), 0), max(max(X), V)
    if not beta > V:
        print(f"  {tag}: outside the active layout (max label {V} >= beta={beta})")
        return "out", None
    if not hi - lo < beta:
        print(f"  {tag}: outside (C3-act) (hi-lo={hi - lo} >= beta={beta})")
        return "out", None
    _, _, _, pads, _, _, _ = active_layout(X, labels, T4, M, spacing=beta)
    A, S = residual_sets(labels, pads)
    L = lam(A, S)
    dA, dS = max(A) - min(A), (max(S) - min(S)) if S else 0
    bnd = max(2 * dA, 2 * dS, dA + dS if S else 0)
    hit = beta in L
    msg = (f"  {tag}: hi-lo={hi - lo} 2(hi-lo)={2 * (hi - lo)} A={sorted(A)} S={sorted(S)} "
           f"max|rho|<={bnd} beta in |Lambda|: {hit}")
    if not hit:
        print(msg + " => sigma^P = 0 [Theorem 3]")
        return "zero", (0, 0)
    if not exact:
        print(msg)
        return "hit", None
    t = time.time()
    fours, nrel, N = count_fast(labels, pads, beta)
    sp, sv = loads(fours)
    print(msg + f"; exact: N={N} index relations={nrel} P-strays={len(fours)} sigma^P_P={sp} sigma^P_V={sv}")
    print(f"    [{tag} {time.time() - t:.1f} s]", file=sys.stderr)
    return "hit", (sp, sv)


def main():
    t0 = time.time()
    print("# REACHIND10 (t-cf1dc2a04d): sigma^P of the active pad layout (beta = 149, l = 26)")
    print("1. REACHIND2's two active rows")
    for name, a, b, s, labels in it.rows():
        kind, res = analyse(f"active {name} F({a},{b})", sorted(s), labels)
        assert kind == "zero" or res == (0, 0)
        _, _, _, pads, _, _, _ = active_layout(sorted(s), labels, ELL ** 2, ELL ** 8)
        t = time.time()
        fours, nrel, N = count_fast(labels, pads, 149)
        assert not fours
        print(f"    exact counter anyway: N={N}, index relations e1+e2-e3-e4=+-1: {nrel}, P-strays: {len(fours)} "
              f"(= reachind9.log's sigma^P_P = sigma^P_V = 0)")
        print(f"    [{name} exact {time.time() - t:.1f} s]", file=sys.stderr)
    print("2. the 89 REACHIND6 sweep cores under the active layout")
    tally = Counter()
    worst = (0, 0)
    for tag, X, labels in sweep():
        kind, res = analyse(tag, X, labels)
        tally[kind] += 1
        if res:
            worst = max(worst, res)
    assert sum(tally.values()) == 89
    print(f"   tally: {dict(sorted(tally.items()))}; largest (sigma^P_P, sigma^P_V) = {worst}")
    print("3. counter validation against brute force (small T4, spacing chosen inside Lambda)")
    for name, a, b, s, labels in it.rows():
        X = sorted(s)
        V = max(v for _, v in labels)
        for T4 in (40, 60):
            _, _, _, pads0, _, _, _ = active_layout(X, labels, T4, ELL ** 8)
            A, S = residual_sets(labels, pads0)
            for beta in sorted(x for x in lam(A, S) if x > V)[:3]:
                _, _, _, pads, _, _, _ = active_layout(X, labels, T4, ELL ** 8, spacing=beta)
                fast, nrel, N = count_fast(labels, pads, beta)
                brute = count_brute(labels, pads, beta)
                assert fast == brute, (name, T4, beta, len(fast), len(brute))
                assert loads(fast)[0] <= 48 and loads(fast)[1] <= 32 * N, "Lemma 7 bounds"
                print(f"  {name} T4={T4} N={N} beta={beta}: index relations={nrel}, "
                      f"P-strays fast={len(fast)} = brute={len(brute)}, loads={loads(fast)}")
    print("   synthetic label sets with sum labels (pads need no core relation), all three residual cases")
    X = sorted(list(it.rows())[1][3])
    for labels in ([("R", 10), ("R", 13), ("T", 3), ("T", 7)], [("R", 9), ("T", 2), ("T", 11)], [("R", 8), ("R", 12)]):
        V = max(v for _, v in labels)
        _, _, _, pads0, _, _, _ = active_layout(X, labels, 40, ELL ** 8, spacing=V + 1)
        A, S = residual_sets(labels, pads0)
        for beta in sorted(x for x in lam(A, S) if x > V):
            _, _, _, pads, _, _, _ = active_layout(X, labels, 40, ELL ** 8, spacing=beta)
            fast, nrel, N = count_fast(labels, pads, beta)
            brute = count_brute(labels, pads, beta)
            assert fast == brute, (labels, beta, len(fast), len(brute))
            assert loads(fast)[0] <= 48 and loads(fast)[1] <= 32 * N, "Lemma 7 bounds"
            print(f"  {labels} T4=40 N={N} beta={beta}: index relations={nrel}, "
                  f"P-strays fast={len(fast)} = brute={len(brute)}, loads={loads(fast)}")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
