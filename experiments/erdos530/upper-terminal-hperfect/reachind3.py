"""REACHIND3 (Erdos #530, BOUND P5g, t-79346db55d): the ordinary stage before INDUCED_TERM2's final-table inputs.

For every INDUCED_TERM2 row (six ordinary-table hosts, two final-table hosts) we rebuild the host C exactly as
induced_term2.run does (induced_term2.level / plan, unchanged) and replay the ordinary stage of REACHMOB's handoff:
M = L^16, m = L^8, ell = ceil(m^(1/4)) = L^2, the ordinary table (ell, ell, ell^2, ell^2, ell^3), the same Sidon
target I.  We assert:
  * the hypotheses of REACHIND2's lemma with Q = {} (idle case) and sigma_P = sigma_V = 0: every additive four-set
    of C is normal (N1 record + completion, N2 pad + completion, N3 inside X), the dummy lies in none, every pad
    carries only its own label, D_c < ell^2 for every label (Q empty), (Grec), (G1), (G2) P* < ell^2,
    (G3) V* < ell^3; and every initial pair / vertex load is at most P* / V*;
  * the accepted refiner reach_fastrefine.refine (unchanged, check=True) at the ordinary table and level ell stops
    on its first eligibility test: 1 step, F = E = {}, U = C.  So F1 u U1 = C is passed to the final refinement
    unchanged, and for the final-table rows the final stage is INDUCED_TERM2's own run on C (its log).
Run (from this directory):  python3 -B reachind3.py > reachind3.log
Imports reach_fastrefine, induced_term2 (row, level, ROWS, FINAL_ROWS), induced, induced_term; nothing copied.
Deterministic; timings on stderr only.
"""
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reach_fastrefine import refine, thresholds, additive_quads
from induced import family
from induced_term import rels
import induced_term2 as it2

# |C| as printed in induced_term2.log, to tie the rebuilt hosts to INDUCED_TERM2's rows
LOGGED_C = {("INDUCED_B", 21, 23, "ordinary"): 609, ("INDUCED_B", 25, 27, "ordinary"): 601,
            ("INDUCED_B", 31, 41, "ordinary"): 1085, ("INDUCED5", 21, 23, "ordinary"): 443,
            ("INDUCED5", 27, 29, "ordinary"): 671, ("INDUCED5", 33, 45, "ordinary"): 1099,
            ("INDUCED_B", 21, 23, "final"): 10329, ("INDUCED5", 21, 23, "final"): 4661}


def host(name, a, b, table):
    """The INDUCED_TERM2 host, assembled from induced_term2.level's plan as induced_term2.run assembles it."""
    sites, labels = it2.row(name, a, b)
    adj, _ = family(a, b)
    n = len(adj)
    X = sorted(sites)
    want = {frozenset((sites[i], sites[j])) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1}
    GX = {frozenset((u, v)) for u, v in combinations(X, 2) if rels(u, v, labels)}
    assert GX == want, "placement must induce F(a,b)"
    Delta = max(sum(x in e for e in GX) for x in X)
    L, R, P = it2.level(X, labels, Delta, table)
    I = sorted(v for pr in P["rec"].values() for v in pr)
    padsites = {v for c in P["pads"] for pr in P["pads"][c] for v in pr}
    core = set(X) | padsites | set(I)
    dummy = L ** 16 + min(core) - 1
    C = sorted(core | {dummy})
    assert len(C) == LOGGED_C[(name, a, b, table)]
    return dict(X=X, labels=labels, GX=GX, Delta=Delta, L=L, R=R, P=P, I=I, dummy=dummy, C=C, n=n)


def run(name, a, b, table):
    t0 = time.time()
    h = host(name, a, b, table)
    X, labels, GX, L, R, P, I, C, n = (h[k] for k in ("X", "labels", "GX", "L", "R", "P", "I", "C", "n"))
    Xs = set(X)
    ell = L * L
    M = L ** 16
    assert (ell - 1) ** 8 < M <= ell ** 8 and (L - 1) ** 16 < M <= L ** 16    # REACHMOB's handoff levels
    T1, T2, T3, T4, T5 = thresholds(ell, "ordinary")
    rec, pads = P["rec"], P["pads"]
    recof = {v: c for c, pr in rec.items() for v in pr}
    padof = {v: (c, frozenset(pr)) for c in pads for pr in pads[c] for v in pr}
    lab = {e: rels(*sorted(e), labels) for e in GX}
    x = {c: sum(c in lab[e] for e in GX) for c in labels}
    m = {c: len(pads[c]) for c in labels}
    D = {c: x[c] + m[c] for c in labels}
    # every pad carries exactly its own label
    for c in pads:
        for pr in pads[c]:
            assert rels(*sorted(pr), labels) == [c], (c, pr)

    def completion(z, c):
        z = frozenset(z)
        if z <= Xs:
            return c in rels(*sorted(z), labels)
        return all(v in padof for v in z) and padof[min(z)] == (c, z)

    quads = additive_quads(C)
    pl, vl = Counter(), Counter()
    kinds = Counter()
    for q in quads:
        assert h["dummy"] not in q, "(S2): the dummy lies in no four-set"
        rs = [v for v in q if v in recof]
        ps = [v for v in q if v in padof]
        if rs:      # (N1): rec(c) and a completion of c
            assert len(rs) == 2 and recof[rs[0]] == recof[rs[1]], q
            assert completion([v for v in q if v not in rs], recof[rs[0]]), q
            kinds["N1"] += 1
        elif ps:    # (N2): a pad and a completion of its label
            c, pr = padof[ps[0]]
            assert pr <= set(q) and completion(set(q) - pr, c), q
            kinds["N2"] += 1
        else:
            assert set(q) <= Xs
            kinds["N3"] += 1
        for p in combinations(q, 2):
            pl[p] += 1
        for v in q:
            vl[v] += 1
    nq = len(quads)
    del quads
    assert sum(kinds.values()) == nq          # no stray four-set: sigma_P = sigma_V = 0

    # REACHIND2's lemma, idle case Q = {}
    Q = [c for c in labels if D[c] >= ell ** 2]
    assert not Q, "Q must be empty"
    assert h["Delta"] < T1                                                      # (G1)
    # (Grec): every pair with a recorded site has load < ell^2 (its own recorded pair has load D_c)
    for p, k in pl.items():
        if p[0] in recof or p[1] in recof:
            own = p[0] in recof and p[1] in recof and recof[p[0]] == recof[p[1]]
            assert k == (D[recof[p[0]]] if own else k) and (own or k <= 2), (p, k)
            assert k < T4
    # P*, V* with sigma = 0 and Q = {}
    Pe = max(R - 2 + sum(m[c] + 1 for c in lab[e]) for e in GX)
    Pstar = max(2, max(D.values()), Pe)
    deg_term = {z: sum(m[c] + 1 for e in GX if z in e for c in lab[e]) for z in X}
    Vstar_num = max(3 * max(D.values()), max((n - 1) * (R - 2) + 3 * deg_term[z] for z in X))   # 3 V*
    assert Pstar < T4 and Vstar_num < 3 * T5                                    # (G2), (G3)
    mp, mv = max(pl.values()), max(vl.values())
    assert mp <= Pstar and 3 * mv <= Vstar_num
    # the explicit idle criterion of REACHIND3 sec. 2 at this row (Delta <= 3 labelled edges, <= 2 labels each)
    T4f = thresholds(L, "final")[3] if table == "final" else thresholds(L, "ordinary")[3]
    assert R + 2 * T4f < ell ** 2 and (n - 1) * (R - 2) + 18 * (T4f + 1) < 3 * ell ** 3

    # the ordinary stage itself
    shift = 1 - C[0]
    U, adj, F, E, origin, steps, nqr = refine([c + shift for c in C], [v + shift for v in I], ell,
                                              check=True, table="ordinary")
    assert nqr == nq
    assert steps == 1 and not F and not E and not origin and U == {c + shift for c in C}
    assert max(C) + shift == M and min(C) + shift == 1

    labtxt = ", ".join(f"{'sum' if t == 'R' else 'len'} {v}" for t, v in labels)
    print(f"{name} F({a},{b}) [{labtxt}] INDUCED_TERM2 table={table} L={L}: ordinary stage at ell=L^2={ell} "
          f"(T1,T4,T5={T1},{T4},{T5}); |C|={len(C)} n={n} R={R}")
    print(f"    four-sets={nq}: N1={kinds['N1']} N2={kinds['N2']} N3={kinds['N3']} stray=0; "
          f"D_c={[D[c] for c in labels]} (Q empty); P*={Pstar} < {T4}, V*={Vstar_num / 3:.1f} < {T5}; "
          f"initial max pair/vertex load {mp}/{mv}")
    print(f"    refine: idle, 1 step, F=E={{}}, U=C: the final refinement receives C unchanged", flush=True)
    print(f"{name} F({a},{b}) {table}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    t0 = time.time()
    print("# REACHIND3 (t-79346db55d): ordinary stage at ell = L^2 before INDUCED_TERM2's hosts (M = L^16)")
    want = sys.argv[1:]
    for table, rows in (("ordinary", it2.ROWS), ("final", it2.FINAL_ROWS)):
        for name, a, b in rows:
            if want and f"{name}:{a},{b}:{table}" not in want:
                continue
            run(name, a, b, table)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
