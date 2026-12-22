"""THREEMAP §4 (Erdos #530, BOUND P8f, t-176a3b09c8): the TTT/TTR atoms of THREEMAP §2 occur as induced
components of terminal graphs of the accepted refiner.

For an atom host X with signature sigma (a list of ("T", d) / ("R", s)), G_sigma(X) has exactly the edges
that one rule-4 "Yes" per map inserts, on a recorded pair of that relation.  We run the accepted refiner
(reach_fastrefine.refine) on
    C = X  u  pads  u  I  u  {L^16},      target I = the sites of the recorded pairs,
where each relation class is padded with far isolated pairs up to T4 pairs (so its recorded pair is in
>= T4 active quadruples).  Asserted: the run answers exactly |sigma| rule-4 queries "Yes", removes nothing,
and stops; the terminal edge set is G_sigma(X) plus the pad K2s; G[X] is a union of components; (T0)-(T5)
on the output; the exact non-h-perfection certificate of THREEMAP §2 on the terminal G[X]; and the
signature of every edge of G[X] (its recorded pair's relation) lies in sigma and all of sigma is used.

Run (from this directory):  python3 -B threemap_reach.py > threemap_reach.log
Standard library only; deterministic; timings and RSS on stderr only.
"""
import resource
import sys
import time
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import twomap as TW                                                      # noqa: E402
from threemap import certify                                             # noqa: E402
from reach_fastrefine import refine, thresholds, additive_quads         # noqa: E402


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))


def sidon_et(cnt):
    """Erdos-Turan Sidon set {2pj + (j^2 mod p) + 1 : 0 <= j < p}, p >= cnt prime; first cnt elements."""
    p = max(cnt, 2)
    while not is_prime(p):
        p += 1
    return sorted(2 * p * j + (j * j % p) + 1 for j in range(p))[:cnt]


def relation(u, v, sigma):
    return [c for c in sigma if (c[0] == "R" and u + v == c[1]) or (c[0] == "T" and abs(u - v) == c[1])]


def build(X, sigma, T4, L):
    """Host C (centred coordinates), target I, recorded pair per map, pads, shift into [1, L^16]."""
    Xs = set(X)
    span = max(map(abs, X)) + max(abs(c[1]) for c in sigma)
    B0 = 4 * span + 1
    A0 = L ** 16 // 12
    cls = {c: [(u, v) for u, v in combinations(sorted(X), 2) if c in relation(u, v, sigma)] for c in sigma}
    # a pair with two relations is killed by whichever recorded pair is queried first, so only
    # single-relation pairs count towards the T4 active quadruples a recorded pair needs
    solo = {c: sum(1 for u, v in cls[c] if len(relation(u, v, sigma)) == 1) for c in sigma}
    need = {c: max(0, T4 - solo[c]) for c in sigma}
    T = iter(sidon_et(sum(need.values())))
    pads = {}
    for c in sigma:
        pads[c] = []
        for _ in range(need[c]):
            t = next(T) * B0
            pads[c].append((c[1] - t, t) if c[0] == "R" else (t, t + c[1]))
    rec = {}
    for j, c in enumerate(sigma):
        a = (j + 1) * A0 + 7 ** (j + 1)
        rec[c] = (-a, a + c[1]) if c[0] == "R" else (-a, -a + c[1])
    I = sorted(v for pr in rec.values() for v in pr)
    padsites = {v for c in pads for pr in pads[c] for v in pr}
    assert 3 * max(map(abs, padsites | Xs)) < A0
    core = Xs | padsites | set(I)
    assert len(core) == len(Xs) + len(padsites) + len(I)
    shift = 1 - min(core)
    dummy = L ** 16 - shift
    assert max(core) < dummy
    C = sorted(core | {dummy})
    assert all(solo[c] + len(pads[c]) >= T4 for c in sigma)
    return C, I, rec, pads, cls, shift, dummy


def run(name, X, sigma, x, alpha, table, L):
    t0 = time.time()
    X = sorted(X)
    Xs = set(X)
    T1, T2, T3, T4, T5 = thresholds(L, table)
    C, I, rec, pads, cls, shift, dummy = build(X, sigma, T4, L)
    want_X = {frozenset((u, v)) for u, v in combinations(X, 2) if relation(u, v, sigma)}
    want_pad = {frozenset(pr) for c in pads for pr in pads[c]}

    Us, adjs, Fs, Es, origs, steps, nq = refine([c + shift for c in C], [v + shift for v in I], L, table=table)
    assert min(C) + shift == 1 and max(C) + shift == L ** 16
    U = {u - shift for u in Us}
    adjr = {u - shift: {z - shift for z in adjs[u]} for u in Us}
    F = [f - shift for f in Fs]
    E = {frozenset(z - shift for z in e) for e in Es}
    origin = {frozenset(z - shift for z in e): (t[0], tuple(z - shift for z in t[1])) for e, t in origs.items()}

    # --- the run: |sigma| rule-4 "Yes", nothing removed, edges exactly as planned
    assert sorted(F) == I, "F must be exactly the recorded sites"
    assert U == set(C) - set(I), "no vertex removed"
    assert steps == len(sigma) + 1, steps
    assert E == want_X | want_pad, "terminal edge set"
    pair_of = {v: c for c, pr in rec.items() for v in pr}
    used = Counter()
    for e, tag in origin.items():
        assert isinstance(tag, tuple) and tag[0] == "4yes"
        a, b = sorted(e)
        c = pair_of[tag[1][0]]
        assert pair_of[tag[1][1]] == c and c in relation(a, b, sigma)
        if e <= Xs:
            used[c] += 1
    assert set(used) == set(sigma), "every map of sigma witnesses an edge of G[X]"
    assert all(adjr[v] <= Xs for v in X)                              # G[X] is a union of components
    assert all(len(adjr[v]) == 1 for v in U - Xs - {dummy}) and not adjr[dummy]

    # --- (T0)-(T5) at M = L^16, m = L^8, n0 = 24m
    m = L ** 8
    n0 = 24 * m
    assert len(U) <= n0 and len(F) <= 12 * len(C) // L                # (T0)
    Delta = max(len(adjr[v]) for v in U)
    assert Delta < T1                                                  # (T1): rule 1 ineligible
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
    # (T5): every edge is a record pair (sum in F+F or difference in F-F); also asserted by refine(check=True).
    sums = {a + b for a, b in combinations(F, 2)}
    diffs = {abs(a - b) for a, b in combinations(F, 2)}
    assert all(sum(e) in sums or max(e) - min(e) in diffs for e in map(tuple, E))

    # --- the atom, read off the terminal graph
    adj = TW.graph(X, lambda u, v: v in adjr[u])
    al, val = certify(adj, x)
    assert al == alpha
    sig = sorted(f"{t}{v}" for t, v in used)
    print(f"{name} table={table} L={L} (T1..T5={T1},{T2},{T3},{T4},{T5}) M=L^16:", flush=True)
    print(f"    X={X} |C|={len(C)} additive 4-sets of C={nq}; F={len(F)} sites; "
          f"X-pairs per map {[len(cls[c]) for c in sigma]}, pads {[len(pads[c]) for c in sigma]}")
    print(f"    run: {len(sigma)} rule-4 'Yes', 0 removals, {steps} steps; |U|={len(U)}; terminal |E|={len(E)} = "
          f"{len(want_X)} (G[X] = G_sigma(X)) + {len(want_pad)} pad K2s; Delta={Delta} < {T1}")
    print(f"    edge-free 4-sets={len(free)} <= Q4={Q4}; max pair load {max(pl.values(), default=0)} < T4, "
          f"max vertex load {max(vl.values(), default=0)} < T5")
    print(f"    terminal G[X]: alpha={al}, certificate x(V)={val} > alpha (not h-perfect); "
          f"edge witnesses per map {dict(sorted((f'{t}{v}', n) for (t, v), n in used.items()))}; signature {sig}")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{name} {table} L={L}: {time.time() - t0:.1f} s, peak RSS {rss} KiB", file=sys.stderr, flush=True)


def ttt(k, g=1):
    X = [g * i for i in range(k + 2)]
    x = [Fr(1, 3) if i in (0, 1, k, k + 1) else (Fr(2, 3) if i % 2 == 0 else Fr(1, 3)) for i in range(k + 2)]
    return f"F_TTT(g={g},k={k})", X, [("T", g), ("T", g * k), ("T", g * (k + 1))], x, k // 2


def ttr(g=1):
    X = [g * u for u in (-3, -1, 0, 1, 2, 3)]
    return f"F_TTR(g={g})", X, [("T", g), ("T", 2 * g), ("R", 0)], [Fr(2, 3)] + [Fr(1, 3)] * 5, 2


if __name__ == "__main__":
    t0 = time.time()
    print("# THREEMAP §4 (t-176a3b09c8): F_TTT / F_TTR atoms as induced components of terminal graphs")
    rows = ([(ttr(g), "ordinary", 5) for g in (1, 2, 3)]
            + [(ttt(k, g), "ordinary", 5) for g in (1, 2) for k in (4, 6, 8, 20)]
            + [(ttr(), "ordinary", 8), (ttt(4), "ordinary", 8)]
            + [(ttr(), "final", 5), (ttt(4), "final", 5), (ttt(6), "final", 5)])
    if len(sys.argv) > 1:
        rows = [rows[int(i)] for i in sys.argv[1:]]
    for (name, X, sigma, x, alpha), table, L in rows:
        run(name, X, sigma, x, alpha, table, L)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
