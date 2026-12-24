"""P9ag (MOBTERM_TAU6.md §3 [open], task t-d641e3bb10): Lemma M° on H = M(k,k) for k = 5, 7, exactly.

Lemma M° concerns the sets T of k-2 H-sites that Lemma F (MOBTERM_TAU6 §2) does not settle after any automorphism.
This script
  (1) checks the paper characterisation (MOBTERM_TAU7 §1): such T are exactly the sets that meet a row of every
      mirror pair {r, k-1-r} and whose column set is a vertex cover of the column cycle C_k (columns c, c+1 mod k);
      the count is compared with mobterm_tau6.leftover (360 at k=5, 217,728 at k=7);
  (2) lists the Aut(H)-orbits of these sets (Aut(H) acts freely: every orbit has 2k sets);
  (3) for every orbit representative finds an odd-face K4 subdivision of H - T inside a "partial frame":
      the subgraph of H - T on a few rows and columns (row edges of the chosen rows, column edges of the chosen
      columns, every closure edge with both ends on them), searched exactly with mobterm_tau6.find_odd_k4.  Frames are
      tried in tiers: 2 rows + 2 columns, then 3+2, 2+3 and 3+3; inside a tier, fewest T-sites on the frame first;
  (4) replays every witness on every set of the orbit: g(witness) is checked by ep2.verify_k4 in H and asserted
      to avoid g(T).
  (5) k = 9: the same search on 100 seeded random sets with the §1 property (a sample, not a proof).
A witness found is a proof for that T; a frame tier that finds none is reported, never silently skipped.
Deterministic; timings on stderr only; refuses to run without assertions.
Run: python3 -B mobterm_tau7.py > mobterm_tau7.log
"""
import random
import sys
import time
from collections import Counter
from itertools import combinations
from multiprocessing import Pool

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep2                                         # noqa: E402
import mobterm_tau3                                # noqa: E402
import mobterm_tau6                                # noqa: E402

K = None
CTX = {}


def setup(k):
    adjH, idx, closure = ep2.mobius(k, k)
    auts = mobterm_tau3.automorphisms(adjH, k)
    assert len(auts) == 2 * k
    CTX.update(k=k, adjH=adjH, idx=idx, closure=closure, auts=auts,
               clo={frozenset(e) for e in closure})


def characterised(k, T):
    """MOBTERM_TAU7 §1: T meets every mirror pair of rows, and cols(T) covers every edge {c, c+1 mod k}."""
    rows = {v // k for v in T}
    cols = {v % k for v in T}
    return (all(r in rows or k - 1 - r in rows for r in range((k - 1) // 2))
            and all(c in cols or (c + 1) % k in cols for c in range(k)))


def family_middle(k, r):
    """MOBTERM_TAU7 Lemma G: middle row m and a row r > m, branch vertices x=(m,0), x'=(m,k-1), y=(r,0), y'=(r,k-1).
    x-x' and y-y' are the rows; x-y and x'-y' are column segments; x-y' goes up column 0 to row k-1-r and through the
    closure edge (k-1-r,0)-(r,k-1); x'-y goes up column k-1 to row 0, through the closure edge (0,k-1)-(k-1,0) and
    up column 0 from row k-1 to row r."""
    adjH, idx, _ = ep2.mobius(k, k)
    m = (k - 1) // 2
    assert m < r < k
    col = lambda c, a, b: [idx(q, c) for q in (range(a, b + 1) if a <= b else range(a, b - 1, -1))]  # noqa: E731
    x, xp, y, yp = idx(m, 0), idx(m, k - 1), idx(r, 0), idx(r, k - 1)
    paths = {
        (x, xp): [idx(m, c) for c in range(k)],
        (y, yp): [idx(r, c) for c in range(k)],
        (x, y): col(0, m, r),
        (xp, yp): col(k - 1, m, r),
        (x, yp): col(0, m, k - 1 - r) + [yp],
        (xp, y): col(k - 1, m, 0) + col(0, k - 1, r),
    }
    return adjH, paths, set().union(*paths.values())


def check_middle(kmax):
    n = 0
    for k in range(5, kmax + 1, 2):
        for r in range((k + 1) // 2, k):
            adjH, paths, used = family_middle(k, r)
            assert ep2.verify_k4(adjH, paths) is not None
            n += 1
    return n


def covered_middle(k, T):
    """Lemma G applies to some Aut-image of T."""
    uses = [family_middle(k, r)[2] for r in range((k + 1) // 2, k)]
    return any(not ({g[v] for v in T} & U) for g in CTX["auts"] for U in uses)


def leftover_sets(k):
    """All T of k-2 sites not covered by Lemma F after any automorphism; asserted equal to the characterisation."""
    auts = CTX["auts"]
    pos = {v: (v // k, v % k) for v in range(k * k)}
    out = []
    for T in combinations(range(k * k), k - 2):
        left = not any(mobterm_tau6.covered(k, [pos[g[v]] for v in T]) for g in auts)
        assert left == characterised(k, T), T
        if left:
            out.append(T)
    return out


def partial_frame(R, C, S):
    k, idx, adjH = CTX["k"], CTX["idx"], CTX["adjH"]
    V = ({idx(r, c) for r in R for c in range(k)} | {idx(r, c) for c in C for r in range(k)}) - S
    adj = {v: set() for v in V}

    def add(u, v):
        if u in V and v in V:
            assert v in adjH[u]
            adj[u].add(v)
            adj[v].add(u)
    for r in R:
        for c in range(k - 1):
            add(idx(r, c), idx(r, c + 1))
    for c in C:
        for r in range(k - 1):
            add(idx(r, c), idx(r + 1, c))
    for u, v in CTX["closure"]:                      # every closure edge with both ends on the frame
        add(u, v)
    par = {frozenset((u, v)): (1 if frozenset((u, v)) in CTX["clo"] else 0) for u in adj for v in adj[u]}
    return adj, par


TIERS = [(2, 2), (3, 2), (2, 3), (3, 3)]


def solve(T):
    k = CTX["k"]
    S = set(T)
    nodes_tot = 0
    for tier, (a, b) in enumerate(TIERS):
        fr = [(R, C) for R in combinations(range(k), a) for C in combinations(range(k), b)]
        fr.sort(key=lambda RC: (sum(1 for v in T if v // k in RC[0] or v % k in RC[1]), RC))
        for R, C in fr:
            adj, par = partial_frame(R, C, S)
            w, nodes = mobterm_tau6.find_odd_k4(adj, par)
            nodes_tot += nodes
            if w is not None:
                paths = {tuple(sorted(q)): P for q, P in w.items()}
                res = ep2.verify_k4(CTX["adjH"], paths)
                assert res is not None and not (res[0] & S) and res[0] <= set(adj)
                hit = sum(1 for v in T if v // k in R or v % k in C)
                return T, (tier, R, C, hit, len(res[0]), nodes_tot, sorted(paths.values()))
    return T, None


def replay(T, paths):
    """Map the witness by every automorphism and re-verify it against g(T)."""
    adjH = CTX["adjH"]
    for g in CTX["auts"]:
        gp = {tuple(sorted((g[P[0]], g[P[-1]]))): [g[v] for v in P] for P in paths}
        res = ep2.verify_k4(adjH, gp)
        assert res is not None
        assert not (res[0] & {g[v] for v in T})
    return len(CTX["auts"])


def init(k):
    setup(k)


def main():
    t0 = time.time()
    print("Lemma G family verified by ep2.verify_k4, k=5..25, every row r > m: %d odd-face K4s" % check_middle(25))
    for k in (5, 7):
        setup(k)
        left = leftover_sets(k)
        print("k=%d: sets T of k-2 sites left by Lemma F after any automorphism: %d "
              "(= the characterisation of §1 on every one of the C(%d,%d) sets)" % (k, len(left), k * k, k - 2))
        orb = {}
        for T in left:
            orb.setdefault(min(tuple(sorted(g[v] for v in T)) for g in CTX["auts"]), set()).add(T)
        sizes = Counter(len(o) for o in orb.values())
        assert sizes == Counter({2 * k: len(orb)})
        assert set().union(*orb.values()) == set(left)
        reps = sorted(orb)
        print("  Aut(H)-orbits: %d, every one of size 2k = %d" % (len(reps), 2 * k))
        gcov = sum(1 for T in reps if covered_middle(k, T))
        print("  orbits settled by Lemma G (middle row family) after some automorphism: %d; left: %d"
              % (gcov, len(reps) - gcov))
        print("  [k=%d enumerated %.1fs]" % (k, time.time() - t0), file=sys.stderr)
        sys.stdout.flush()
        with Pool(3, initializer=init, initargs=(k,)) as pool:
            results = pool.map(solve, reps, chunksize=16)
        stat = Counter()
        hitstat = Counter()
        freeframe = 0
        nmax = 0
        replayed = 0
        for T, res in results:
            assert res is not None, ("no witness in any partial frame", T)
            tier, R, C, hit, size, nodes, paths = res
            stat[TIERS[tier]] += 1
            hitstat[(TIERS[tier], hit)] += 1
            nmax = max(nmax, nodes)
            if hit == 0:
                freeframe += 1
            replayed += replay(T, paths)
            if k == 5:
                pos = lambda v: (v // k, v % k)          # noqa: E731
                br = sorted({pos(P[0]) for P in paths} | {pos(P[-1]) for P in paths})
                print("  T=%s  frame rows %s cols %s (T-sites on it %d)  branch %s  |V(K4)|=%d"
                      % (sorted(pos(v) for v in T), R, C, hit, br, size))
        assert replayed == len(left)
        print("  every orbit representative has an odd-face K4 in a partial frame of H - T; witnesses replayed "
              "by ep2.verify_k4 on all %d sets (all %d automorphisms per orbit)" % (len(left), 2 * k))
        print("  first tier that succeeds (rows, cols): %s" % sorted(stat.items()))
        print("  (tier, T-sites on the frame): %s" % sorted(hitstat.items()))
        print("  representatives settled by a frame with no T-site (fully free lines): %d; max search nodes %d"
              % (freeframe, nmax))
        print("  [k=%d done %.1fs]" % (k, time.time() - t0), file=sys.stderr)
        sys.stdout.flush()

    # k = 9: the leftover sets are too many to enumerate (C(81,7) sets); a seeded random sample of them instead.
    k, nsample = 9, 100
    setup(k)
    rng = random.Random(9)
    sample = []
    while len(sample) < nsample:
        T = tuple(sorted(rng.sample(range(k * k), k - 2)))
        if characterised(k, T):
            sample.append(T)
    with Pool(3, initializer=init, initargs=(k,)) as pool:
        results = pool.map(solve, sample, chunksize=4)
    stat = Counter()
    for T, res in results:
        assert res is not None, ("no witness in any partial frame", T)
        stat[(TIERS[res[0]], res[3])] += 1
        assert replay(T, res[6]) == 2 * k
    print("k=9 [sampled, not exhaustive]: %d random sets T with the §1 property (seed 9), each with an odd-face K4 "
          "in a partial frame, replayed under all 18 automorphisms" % nsample)
    print("  (tier, T-sites on the frame): %s" % sorted(stat.items()))
    print("  [k=9 sample done %.1fs]" % (time.time() - t0), file=sys.stderr)


if __name__ == "__main__":
    main()
