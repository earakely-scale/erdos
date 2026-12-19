"""DENSITY4_CROSS.md: DENSITY3's block-layout inequality with cross-block edges (Erdős #530, BOUND P6b).

For every host row of density3_check.py (imported unchanged; same builders, same lex refinement) it
computes, on the final live set U and edge set E:

  c        number of cross-block edges (E_x), E_in the within-block edges, eps = c / n,
  n_max    the largest number of live sites in one block,
  r_j, R, N, S2, Wmax, Qa, Qd   as in DENSITY3.md,
  Qx_a     alive cross four-sets, Qx_dnn dead cross four-sets whose two within-block pairs are nonedges,
  T'_in    the largest initial load of a within-block edge,

and asserts the note's statements:

  (L1)  every four-set of U meeting two blocks has two sites in each, the two within-block pairs have
        equal difference, and it is alive iff none of its six pairs is an edge;
  (L3)  S2 - sum_j sum_d r_j(d)^2 = 2 (Qx_a + Qx_dnn)   and   S2 <= 3N + 4Qa + 4Qd;
  (Qd)  Qd <= sum_{e in E_in} load0(e) + sum_{e in E_x} q(e),  q(e) = #four-sets of U containing e,
        and q(e) <= 2 (n_max - 1) for every cross edge;
  (B)   for a within-block nonedge pair p of difference d in block i: R(d) - r_i(d) equals the number of
        cross four-sets through p whose other within-block pair is a nonedge, and the dead ones among
        them number at most 2 (deg_x(a) + deg_x(b)), deg_x the cross-edge degree;
  (A)   on the terminal (real) rows: N^2 <= Wmax * S2 < Wmax * (3N + nV + 4|E_in| T'_in + 8 c n_max),
        every live pair has alive load < T and every live site alive load < V.

Every accepted row has c = 0. To exercise the cross-edge terms, each row with b >= 2 blocks is also
re-checked after adding ceil(eps n) seeded random cross-block pairs of U to E (eps = 0.05 and 0.25).
That edge set is not a terminal state, so only the combinatorial statements (L1), (L3), (Qd), (B)
are asserted on it; (A) needs Lemma 2 (termination) and is asserted on the real rows only.
No existing script or log changes. Default run writes density4_cross.log (stdout); per-row times go
to stderr.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import ceil
from pathlib import Path
import random
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density3_check
from density3_check import ROWS, thresholds, Refiner

PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


def analyse(U, E, block, ref):
    """Combinatorial part: (L1), (L3), (Qd), (B) for the live set U and any edge set E."""
    byb = defaultdict(list)
    for v in U:
        byb[block[v]].append(v)
    n_max = max(len(vs) for vs in byb.values())
    Ex = {e for e in E if len({block[v] for v in e}) == 2}
    Ein = E - Ex
    degx = Counter(v for e in Ex for v in e)
    inU = [q for q in ref.quads if all(v in U for v in q)]
    Qa = Qd = Qxa = Qxdnn = 0
    qx = Counter()                                   # four-sets of U through each cross edge
    xa, xd = Counter(), Counter()                    # per within-block pair: alive / dead nn cross
    for q in inU:
        prs = [frozenset((q[a], q[b])) for a, b in PAIRS]
        dead = any(p in E for p in prs)
        Qd += dead
        Qa += not dead
        for p in prs:
            if p in Ex:
                qx[p] += 1
        bs = Counter(block[v] for v in q)
        if len(bs) == 1:
            continue
        assert sorted(bs.values()) == [2, 2], q          # (L1)
        i, j = bs
        pi = tuple(sorted(v for v in q if block[v] == i))
        pj = tuple(sorted(v for v in q if block[v] == j))
        assert pi[1] - pi[0] == pj[1] - pj[0], q
        if frozenset(pi) in E or frozenset(pj) in E:
            continue
        if dead:
            Qxdnn += 1
            xd[pi] += 1
            xd[pj] += 1
        else:
            Qxa += 1
            xa[pi] += 1
            xa[pj] += 1
    per_block = {}
    Rd = Counter()
    for j, vs in byb.items():
        vs.sort()
        cnt = Counter()
        for a, b in combinations(vs, 2):
            if frozenset((a, b)) not in E:
                cnt[b - a] += 1
        per_block[j] = cnt
        Rd.update(cnt)
    N = sum(Rd.values())
    S2 = sum(x * x for x in Rd.values())
    within = sum(sum(x * x for x in c.values()) for c in per_block.values())
    assert S2 - within == 2 * (Qxa + Qxdnn), (S2 - within, Qxa, Qxdnn)          # (L3) cross identity
    assert S2 <= 3 * N + 4 * Qa + 4 * Qd, (S2, N, Qa, Qd)                          # (L3)
    load0_in = sum(len(ref.by_pair.get(tuple(sorted(e)), ())) for e in Ein)
    assert Qd <= load0_in + sum(qx.values())                                     # (Qd)
    assert all(qx[e] <= 2 * (n_max - 1) for e in Ex)
    qx_max = max((qx[e] for e in Ex), default=0)
    for j, vs in byb.items():                                                    # (B)
        for a, b in combinations(vs, 2):
            if frozenset((a, b)) in E:
                continue
            assert xa[(a, b)] + xd[(a, b)] == Rd[b - a] - per_block[j][b - a], (a, b)
            assert xd[(a, b)] <= 2 * (degx[a] + degx[b]), (a, b)
    Wmax = max(vs[-1] - vs[0] for vs in byb.values())
    assert N * N <= Wmax * S2
    return dict(b=len(byb), n=len(U), c=len(Ex), Ein=Ein, n_max=n_max, N=N, S2=S2, Qa=Qa, Qd=Qd,
                Qxa=Qxa, Qxdnn=Qxdnn, Wmax=Wmax, qx_max=qx_max, byb=byb)


def add_cross(U, E, block, count, seed):
    rng = random.Random(seed)
    Us = sorted(U)
    E2 = set(E)
    added = 0
    while added < count:
        a, b = rng.sample(Us, 2)
        p = frozenset((a, b))
        if block[a] != block[b] and p not in E2:
            E2.add(p)
            added += 1
    return E2


def fmt(name, level, table, kind, r):
    eps = r["c"] / r["n"]
    return (f"| {name} | {level} | {table} | {kind} | {r['b']} | {r['n']} | {r['c']} | {eps:.3f} | "
            f"{r['n_max']} | {r['N']:,} | {r['S2']:,} | {r['Qa']:,} | {r['Qd']:,} | {r['Qxa']:,} | "
            f"{r['Qxdnn']:,} | {3 * r['N'] + 4 * r['Qa'] + 4 * r['Qd']:,} | {r['qx_max']} / {2 * (r['n_max'] - 1)} |")


def check(name, level, table, host, target, block):
    t0 = time.time()
    T1, T2, T3, T4, T5 = thresholds(level, table)
    ref = Refiner(host, target, level, table)
    res = ref.run("lex")
    U, E = res["U"], set(res["E"])
    r = analyse(U, E, block, ref)
    # (A) terminal statements on the real row
    alive = res["live_quads"]
    assert len(alive) == r["Qa"]
    pload = Counter(p for q in alive for p in combinations(q, 2))
    vload = Counter(v for q in alive for v in q)
    assert max(pload.values(), default=0) < T4 and max(vload.values(), default=0) < T5
    Tin = max((len(ref.by_pair.get(tuple(sorted(e)), ())) for e in r["Ein"]), default=0)
    bound = 3 * r["N"] + r["n"] * T5 + 4 * len(r["Ein"]) * Tin + 8 * r["c"] * r["n_max"]
    assert r["S2"] < bound and r["N"] ** 2 <= r["Wmax"] * r["S2"]
    rows = [fmt(name, level, table, "terminal", r)]
    if r["b"] >= 2:
        for eps, seed in ((0.05, 1), (0.25, 2)):
            E2 = add_cross(U, E, block, ceil(eps * r["n"]), seed)
            rows.append(fmt(name, level, table, f"+random cross eps={eps}", analyse(U, E2, block, ref)))
    for line in rows:
        print(line, flush=True)
    print(f"{name} L={level} {table}: {time.time() - t0:.0f} s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    only = set(sys.argv[1:])
    print("| host | L | table | edge set | blocks b | live n | cross edges c | c/n | n_max | N | S2 | Qa | Qd | "
          "alive cross | dead cross nn | 3N+4Qa+4Qd | max q(e) / 2(n_max-1) |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for i, (name, level, table, build, args) in enumerate(ROWS):
        if only and str(i) not in only:
            continue
        host, target, block = build(level, table, *args)
        check(name, level, table, host, target, block)
    print("All rows satisfy (L1), (L3), (Qd), (B); real rows also (A).")
