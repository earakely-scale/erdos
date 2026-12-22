"""MOBTERM (Erdos #530, BOUND P8d, t-3fe087a5bd): EP2's Moebius hosts are terminal graphs, on their own sites.

EP2's host X (sums {0, delta}, lengths {1, D}) has exactly the edges that four rule-4 "Yes" answers insert:
one recorded pair per relation.  We run the accepted refiner (reach_fastrefine.refine) on
    C = X  u  pads  u  I  u  {L^16},      target I = the 8 sites of the four recorded pairs,
and assert that it answers exactly those four queries "Yes", removes nothing, and stops with G[X] equal to
EP2's induced odd subdivision of M(k,k).  Then (T0)-(T5) are checked on the output, the EP2 family is rebuilt
inside the terminal graph (tau_family by exact MILP), and SIGFOLD's signature parameters are read off the
recorded pairs.

Run (from this directory):  python3 -B mobterm.py > mobterm.log
Standard library + scipy (through ep.solve_pack_cover); deterministic; timings on stderr only.
"""
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import ep
import ep2
from reach_fastrefine import refine, thresholds, additive_quads



def is_prime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))


def sidon_et(cnt):
    """Erdos-Turan Sidon set {2pj + (j^2 mod p) + 1 : 0 <= j < p} with p >= cnt prime."""
    p = cnt
    while not is_prime(p):
        p += 1
    return sorted(2 * p * j + (j * j % p) + 1 for j in range(p))[:cnt]


def relation(u, v, delta, D):
    out = []
    if u + v == 0:
        out.append(("R", 0))
    if u + v == delta:
        out.append(("R", delta))
    if abs(u - v) == 1:
        out.append(("T", 1))
    if abs(u - v) == D:
        out.append(("T", D))
    return out


def build(X, delta, D, T4, L):
    """Host C (centred coordinates), target I, the recorded pair of each relation, the pads and the shift
    that moves C into [1, L^16] with the dummy site at L^16.
    Pads sit at +-B0*t (t from a Sidon set), B0 > 4(max|X| + D). This does NOT confine additive four-sets with
    pad sites to one pad class: pads of different classes do form additive four-sets (e.g. k=3 ordinary L=12;
    founder 62921, cx-brisk-tern 62889). The run below counts all four-sets of U, these included;
    mobterm_split.py shows that on the five rows none mixes X with pads and U's max loads equal X's own.
    Recorded pairs sit at scale A0 = L^16 // 12 > 3 max|pad|."""
    Xs = set(X)
    B0 = 4 * (max(map(abs, X)) + D) + 1
    A0 = L ** 16 // 12
    cls = {("R", 0): [(x, -x) for x in X if x < 0 and -x in Xs],
           ("R", delta): [(x, delta - x) for x in X if x < delta - x and delta - x in Xs],
           ("T", 1): [(x, x + 1) for x in X if x + 1 in Xs],
           ("T", D): [(x, x + D) for x in X if x + D in Xs]}
    need = {c: max(0, T4 - len(prs)) for c, prs in cls.items()}
    T = iter(sidon_et(sum(need.values())))
    pads = {}
    for c in cls:
        pads[c] = []
        for _ in range(need[c]):
            t = next(T) * B0
            pads[c].append({("R", 0): (-t, t), ("R", delta): (delta - t, t),
                            ("T", 1): (t, t + 1), ("T", D): (t, t + D)}[c])
    # recorded pairs: far out and lexicographically before every other pair
    rec = {("R", 0): (-A0, A0),
           ("R", delta): (-2 * A0 - 7, 2 * A0 + 7 + delta),
           ("T", 1): (-3 * A0 - 49, -3 * A0 - 48),
           ("T", D): (-4 * A0 - 343, -4 * A0 - 343 + D)}
    I = sorted(v for pr in rec.values() for v in pr)
    padsites = {v for c in pads for pr in pads[c] for v in pr}
    assert 3 * max(map(abs, padsites | {0})) < A0
    core = Xs | padsites | set(I)
    shift = 1 - min(core)
    dummy = L ** 16 - shift
    assert max(core) < dummy
    C = sorted(core | {dummy})
    assert len(C) == len(Xs) + len(padsites) + 8 + 1
    assert all(len(cls[c]) + len(pads[c]) >= T4 for c in cls)
    return C, I, rec, pads, cls, shift, dummy


def run(k, table, L):
    t0 = time.time()
    adj, idx, closure, place, paths, sites, S, Dl, tries = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    X = sorted(sites)
    Xs = set(X)
    delta, D = S[1], Dl[1]
    assert S == [0, delta] and Dl == [1, D]
    T1, T2, T3, T4, T5 = thresholds(L, table)
    C, I, rec, pads, cls, shift, dummy = build(X, delta, D, T4, L)
    want_X = {frozenset((u, v)) for u, v in combinations(X, 2) if relation(u, v, delta, D)}
    want_pad = {frozenset(pr) for c in pads for pr in pads[c]}

    # the run is on the translate C + shift, a subset of [1, L^16] with max = L^16; map the output back
    Us, adjs, Fs, Es, origs, steps, nq = refine([c + shift for c in C], [v + shift for v in I], L, table=table)
    assert min(C) + shift == 1 and max(C) + shift == L ** 16
    U = {u - shift for u in Us}
    adjr = {u - shift: {z - shift for z in adjs[u]} for u in Us}
    F = [f - shift for f in Fs]
    E = {frozenset(z - shift for z in e) for e in Es}
    origin = {frozenset(z - shift for z in e): (t[0], tuple(z - shift for z in t[1])) for e, t in origs.items()}

    # --- the run: four "Yes" answers, nothing removed, edges exactly as planned
    assert sorted(F) == I, "F must be exactly the eight recorded sites"
    assert set(U) == set(C) - set(I), "no vertex removed"
    assert steps == 5, steps                                  # four rule-4 queries, then termination
    assert E == want_X | want_pad, "terminal edge set"
    pair_of = {v: c for c, pr in rec.items() for v in pr}
    for e, tag in origin.items():
        assert isinstance(tag, tuple) and tag[0] == "4yes"
        a, b = sorted(e)
        c = pair_of[tag[1][0]]
        assert pair_of[tag[1][1]] == c and relation(a, b, delta, D) == [c]
    assert all(len(relation(*sorted(e), delta, D)) == 1 for e in want_X)   # each X edge has one witness
    # G[X] is a union of components of G: no edge leaves X
    assert all(adjr[x] <= Xs for x in X)
    assert all(len(adjr[v]) == 1 for v in set(U) - Xs - {dummy}) and not adjr[dummy]

    # --- (T0)-(T5) at M = L^16, m = L^8, n0 = 24m
    M, m = L ** 16, L ** 8
    n0 = 24 * m
    assert len(U) <= n0 and len(F) <= 12 * len(C) // L                # (T0)
    Delta = max(len(adjr[v]) for v in U)
    assert Delta < T1                                                  # (T1), rule 1 ineligible
    quads = additive_quads(sorted(U))
    free = [q for q in quads if not any(b in adjr[a] for a, b in combinations(q, 2))]
    Q4 = n0 * L ** 3
    assert len(free) <= Q4                                             # (T2)
    pl, vl = Counter(), Counter()
    for q in free:
        for p in combinations(q, 2):
            pl[p] += 1
        for v in q:
            vl[v] += 1
    assert max(pl.values(), default=0) < T4 and max(vl.values(), default=0) < T5   # rules 4, 5 ineligible
    # no triple was ever stored (no rule-5 "Yes"), so rules 2, 3 are ineligible and the run is terminal.
    # (T5): every edge is a record pair of type sum (c+e in F+F) or difference (|c-e| in F-F); asserted
    # by refine(check=True) and above per relation.
    sums = {a + b for a, b in combinations(F, 2)}
    diffs = {abs(a - b) for a, b in combinations(F, 2)}
    assert all(sum(e) in sums or abs(max(e) - min(e)) in diffs for e in map(tuple, E))  # shift-invariant

    # --- the EP2 family, inside the terminal graph
    ix = {p: i for i, p in enumerate(X)}
    fam = set()
    for V, Ed in ep2.family(k, k):
        A = {place[v] for v in V}
        for e in Ed:
            u, v = sorted(e)
            A |= set(paths[(u, v)])
        vs = sorted(ix[p] for p in A)
        odd, trif, _ = ep.check_atom(X, S, Dl, vs)        # recomputed from the sites ...
        assert odd and trif
        for a, b in combinations(A, 2):                      # ... and equal to the terminal graph on A
            assert (b in adjr[a]) == (frozenset((a, b)) in want_X)
        fam.add(tuple(vs))
    fam = sorted(fam)
    nu, tau, tauf, pack, hit = ep.solve_pack_cover(len(X), fam)
    assert tau == (k - 1) // 2 and nu == 1

    # --- SIGFOLD parameters from the recorded pairs (the witness of every edge is its recorded pair's relation)
    sigs = Counter()
    for A in fam:
        sig = frozenset(pair_of[origin[frozenset((X[a], X[b]))][1][0]]
                        for a, b in combinations(A, 2) if frozenset((X[a], X[b])) in E)
        sigs[sig] += 1
    assert len(sigs) == 1
    (sig,) = sigs
    Sig = sorted(v for t, v in sig if t == "R")
    Dsig = sorted(v for t, v in sig if t == "T")
    g = 0
    for v in Dsig + [s - Sig[0] for s in Sig]:
        g = gcd(g, v)
    Bsig = max(Dsig + [s - Sig[0] for s in Sig])
    assert sig == {("R", 0), ("R", delta), ("T", 1), ("T", D)} and g == 1 and Bsig == D

    loads = [len(cls[c]) for c in sorted(cls)]
    npads = [len(pads[c]) for c in sorted(cls)]
    print(f"k={k} table={table} L={L} (T1..T5={T1},{T2},{T3},{T4},{T5}) M=L^16 m=L^8:", flush=True)
    print(f"    |X|={len(X)} |C|={len(C)} additive 4-sets of C={nq}; recorded pairs F={sorted(F)} (centred; the run is on C + {shift})")
    print(f"    X-pairs per relation (R0,Rdelta,T1,TD)={loads}, pads={npads}; run: 4 rule-4 'Yes', 0 removals, "
          f"{steps} steps; |U|={len(U)}")
    print(f"    terminal: |E|={len(E)} = {len(want_X)} (G[X], equal to EP2's host graph) + {len(want_pad)} pad K2s; "
          f"Delta={Delta} < L; edge-free 4-sets={len(free)} <= Q4={Q4}; max pair load {max(pl.values(), default=0)}"
          f" < T4, max vertex load {max(vl.values(), default=0)} < T5")
    print(f"    EP2 family in the terminal graph: {len(fam)} atoms; tau_family={tau} (tau_f={tauf:.4f}), "
          f"nu_family={nu} (nu_nhp <= 1, EP2 s2); one signature {sorted(sig)}, g={g}, B_sigma={Bsig}")
    print(f"k={k} {table} L={L}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    t0 = time.time()
    print("# MOBTERM (t-3fe087a5bd): EP2's Moebius hosts as terminal graphs of the accepted refiner")
    rows = ((3, "final", 7), (5, "final", 7), (3, "ordinary", 12), (5, "ordinary", 26), (7, "final", 8))
    if len(sys.argv) > 1:
        rows = [rows[int(i)] for i in sys.argv[1:]]
    for k, table, L in rows:
        run(k, table, L)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
