"""P9ac (MOBTERM_TAU5.md §4 [open], task t-cffc6c2c22): the two-row/two-column FRAME test on H = M(k,k).

For odd k, H = ep2.mobius(k, k).  A set T of k-2 H-sites misses at least two rows and at least two columns
(pigeonhole), so H - T contains the frame
    F(r1, r2, c1, c2) = rows r1, r2 (their row edges) + columns c1, c2 (their column edges)
                        + every closure edge with both ends on those rows/columns.
If every frame contains an odd-face K4 subdivision, then tau_nhp >= k-1 on the square host for that k
(MOBTERM_TAU6 §2).  This script decides, EXACTLY, for every k in the list and every (r1<r2, c1<c2), whether the frame
contains an odd-face K4 subdivision:
  * a witness is returned as six H-paths and re-verified by ep2.verify_k4 (internally disjoint, edges of H, all four
    faces odd); its vertices are asserted to lie in the frame;
  * "none" is an exhaustive search: every 4-set of frame vertices of degree >= 3 as branch set, every assignment of
    six internally disjoint simple frame paths (DFS), with odd-face checks as soon as a face is complete.
The exhaustive search is self-tested: on 300 random small graphs with random edge parities its answer agrees with a
brute force over all 6-tuples of simple paths.
Deterministic; timings on stderr only; refuses to run without assertions.
Run: python3 -B mobterm_tau6.py > mobterm_tau6.log
"""
import random
import sys
import time
from itertools import combinations

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep2                                         # noqa: E402
import mobterm_tau3                                # noqa: E402

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
FACES = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]


def face_pairs(f):
    a, b, c = f
    return [(a, b), (a, c), (b, c)]


def simple_paths(adj, s, t, blocked):
    """All simple s-t paths whose interior avoids `blocked` (s, t themselves may be in blocked)."""
    out = []
    path = [s]
    seen = {s}

    def dfs(u):
        for v in sorted(adj[u]):
            if v == t:
                out.append(path + [t])
            elif v not in seen and v not in blocked:
                seen.add(v)
                path.append(v)
                dfs(v)
                path.pop()
                seen.discard(v)
    dfs(s)
    return out


def find_odd_k4(adj, par):
    """Exact: an odd-face K4 subdivision of (adj, edge parity par) as {pair: path}, or None."""
    cand = sorted(v for v in adj if len(adj[v]) >= 3)
    nodes = [0]

    def plen(P):
        return sum(par[frozenset(e)] for e in zip(P, P[1:])) % 2

    for B in combinations(cand, 4):
        Bs = set(B)
        chosen = {}

        def rec(i, used):
            nodes[0] += 1
            if i == 6:
                return True
            a, b = PAIRS[i]
            for P in simple_paths(adj, B[a], B[b], used | Bs):
                inner = set(P[1:-1])
                chosen[(a, b)] = (P, plen(P))
                ok = True
                for f in FACES:
                    fp = face_pairs(f)
                    if (a, b) in fp and all(q in chosen for q in fp):
                        if sum(chosen[q][1] for q in fp) % 2 == 0:
                            ok = False
                            break
                if ok and rec(i + 1, used | inner):
                    return True
                del chosen[(a, b)]
            return False
        if rec(0, set()):
            return {q: chosen[q][0] for q in PAIRS}, nodes[0]
    return None, nodes[0]


def brute(adj, par):
    """Brute force for the self-test: any 4-set, any 6 simple paths (no pruning), then all checks."""
    cand = sorted(v for v in adj if len(adj[v]) >= 3)
    for B in combinations(cand, 4):
        allp = [simple_paths(adj, B[a], B[b], set(B)) for a, b in PAIRS]

        def rec(i, acc):
            if i == 6:
                inner = [set(P[1:-1]) for P in acc]
                if sum(map(len, inner)) != len(set().union(*inner)):
                    return False
                ln = {PAIRS[j]: sum(par[frozenset(e)] for e in zip(P, P[1:])) % 2 for j, P in enumerate(acc)}
                return all(sum(ln[q] for q in face_pairs(f)) % 2 == 1 for f in FACES)
            return any(rec(i + 1, acc + [P]) for P in allp[i])
        if rec(0, []):
            return True
    return False


def selftest():
    rng = random.Random(7)
    hits = 0
    for it in range(300):
        n = rng.randint(4, 7)
        adj = {v: set() for v in range(n)}
        par = {}
        for u, v in combinations(range(n), 2):
            if rng.random() < 0.55:
                adj[u].add(v)
                adj[v].add(u)
                par[frozenset((u, v))] = rng.randint(0, 1)
        w, _ = find_odd_k4(adj, par)
        b = brute(adj, par)
        assert (w is not None) == b, (it, adj, par)
        if w is not None:
            hits += 1
            ln = {frozenset((P[0], P[-1])): sum(par[frozenset(e)] for e in zip(P, P[1:])) for P in w.values()}
            assert len(ln) == 6
    return hits


def frame(k, r1, r2, c1, c2):
    adjH, idx, closure = ep2.mobius(k, k)
    V = {idx(r, c) for r in (r1, r2) for c in range(k)} | {idx(r, c) for c in (c1, c2) for r in range(k)}
    E = set()
    for r in (r1, r2):
        E |= {frozenset((idx(r, c), idx(r, c + 1))) for c in range(k - 1)}
    for c in (c1, c2):
        E |= {frozenset((idx(r, c), idx(r + 1, c))) for r in range(k - 1)}
    E |= {frozenset(e) for e in closure if set(e) <= V}
    adj = {v: set() for v in V}
    for e in E:
        u, v = tuple(e)
        assert v in adjH[u]
        adj[u].add(v)
        adj[v].add(u)
    clo = {frozenset(e) for e in closure}
    par = {e: (1 if e in clo else 0) for e in E}
    return adjH, idx, adj, par


def family_mirror(k, r, c1, c2):
    """MOBTERM_TAU6 Lemma F(i): rows r, r' = k-1-r (r < r'), columns c1 < c2.  Branch vertices
    x1=(r,c1), x2=(r,c2), y1=(r',c1), y2=(r',c2); C = row r + closure + row r' + closure (two closure edges)."""
    adjH, idx, closure = ep2.mobius(k, k)
    rp = k - 1 - r
    row = lambda q, a, b: [idx(q, c) for c in (range(a, b + 1) if a <= b else range(a, b - 1, -1))]  # noqa: E731
    col = lambda c, a, b: [idx(q, c) for q in (range(a, b + 1) if a <= b else range(a, b - 1, -1))]  # noqa: E731
    x1, x2, y1, y2 = idx(r, c1), idx(r, c2), idx(rp, c1), idx(rp, c2)
    paths = {
        (x1, x2): row(r, c1, c2),
        (y1, y2): row(rp, c1, c2),
        (x2, y1): row(r, c2, k - 1) + row(rp, 0, c1),          # through closure (r,k-1)-(r',0)
        (y2, x1): row(rp, c2, k - 1) + row(r, 0, c1),          # through closure (r',k-1)-(r,0)
        (x1, y1): col(c1, r, rp),
        (x2, y2): col(c2, r, rp),
    }
    used = set().union(*paths.values())
    return adjH, paths, used


def family_boundary(k, r1, r2):
    """MOBTERM_TAU6 Lemma F(ii): columns 0 and k-1, rows r1 < r2.  Branch vertices (r1,0), (r2,0), (r1,k-1),
    (r2,k-1); C = column 0 + closure (k-1,0)-(0,k-1) + column k-1 + closure (k-1,k-1)-(0,0)."""
    adjH, idx, closure = ep2.mobius(k, k)
    col = lambda c, a, b: [idx(q, c) for q in (range(a, b + 1) if a <= b else range(a, b - 1, -1))]  # noqa: E731
    a1, a2, b1, b2 = idx(r1, 0), idx(r2, 0), idx(r1, k - 1), idx(r2, k - 1)
    paths = {
        (a1, a2): col(0, r1, r2),
        (b1, b2): col(k - 1, r1, r2),
        (a2, b1): col(0, r2, k - 1) + col(k - 1, 0, r1),        # through closure (k-1,0)-(0,k-1)
        (b2, a1): col(k - 1, r2, k - 1) + col(0, 0, r1),        # through closure (k-1,k-1)-(0,0)
        (a1, b1): [idx(r1, c) for c in range(k)],
        (a2, b2): [idx(r2, c) for c in range(k)],
    }
    used = set().union(*paths.values())
    return adjH, paths, used


def check_families(kmax):
    n = 0
    for k in range(3, kmax + 1, 2):
        for r in range(k // 2):
            for c1, c2 in combinations(range(k), 2):
                adjH, paths, used = family_mirror(k, r, c1, c2)
                assert ep2.verify_k4(adjH, paths) is not None
                _, _, adj, _ = frame(k, r, k - 1 - r, c1, c2)
                assert used <= set(adj)
                n += 1
        for r1, r2 in combinations(range(k), 2):
            adjH, paths, used = family_boundary(k, r1, r2)
            assert ep2.verify_k4(adjH, paths) is not None
            _, _, adj, _ = frame(k, r1, r2, 0, k - 1)
            assert used <= set(adj)
            n += 1
    return n


def covered(k, T):
    """Lemma F applies to the site set T (pairs (r,c))."""
    rows = {r for r, _ in T}
    cols = {c for _, c in T}
    free_rows = [r for r in range(k) if r not in rows]
    assert len(free_rows) >= 2 and k - len(cols) >= 2
    mirror = any(k - 1 - r in free_rows and r != k - 1 - r for r in free_rows)
    boundary = 0 not in cols and k - 1 not in cols
    return mirror or boundary


def leftover(k):
    """Sets T of k-2 H-sites: how many Lemma F does not cover, and how many no Aut-image of which it covers
    (Aut(H) maps odd-face K4 subdivisions to odd-face K4 subdivisions, so the second count is what is left)."""
    adjH, idx, _ = ep2.mobius(k, k)
    auts = mobterm_tau3.automorphisms(adjH, k)
    assert len(auts) == 2 * k
    pos = {idx(r, c): (r, c) for r in range(k) for c in range(k)}
    tot = unc = unc_aut = 0
    for T in combinations(range(k * k), k - 2):
        tot += 1
        if covered(k, [pos[v] for v in T]):
            continue
        unc += 1
        if not any(covered(k, [pos[g[v]] for v in T]) for g in auts):
            unc_aut += 1
    return tot, unc, unc_aut


def parity_lemma(k):
    """Every closure edge joins equal (r+c) colours, every grid edge different ones."""
    adjH, idx, closure = ep2.mobius(k, k)
    col = {idx(r, c): (r + c) % 2 for r in range(k) for c in range(k)}
    clo = {frozenset(e) for e in closure}
    for u in adjH:
        for v in adjH[u]:
            assert (col[u] == col[v]) == (frozenset((u, v)) in clo)
    assert len(clo) == k


def main():
    t0 = time.time()
    print("selftest: exact search == brute force on 300 random graphs, %d with an odd K4" % selftest())
    print("Lemma F families verified by ep2.verify_k4 inside their frames, k=3..25: %d odd-face K4s" % check_families(25))
    for k in (3, 5, 7):
        tot, unc, unc_aut = leftover(k)
        print("k=%d: sets T of k-2 sites %d; not covered by Lemma F %d; not covered by Lemma F after any automorphism %d"
              % (k, tot, unc, unc_aut))
    print("  [%.1fs]" % (time.time() - t0), file=sys.stderr)
    for k in (3, 5, 7, 9):
        parity_lemma(k)
        fails, tot, nmax = [], 0, 0
        for r1, r2 in combinations(range(k), 2):
            for c1, c2 in combinations(range(k), 2):
                adjH, idx, adj, par = frame(k, r1, r2, c1, c2)
                w, nodes = find_odd_k4(adj, par)
                tot += 1
                nmax = max(nmax, nodes)
                if w is None:
                    fails.append((r1, r2, c1, c2))
                    continue
                res = ep2.verify_k4(adjH, {tuple(sorted(q)): P for q, P in w.items()})
                assert res is not None
                assert res[0] <= set(adj)
        print("k=%d: frames %d, with an odd-face K4 %d, without %d; max search nodes %d"
              % (k, tot, tot - len(fails), len(fails), nmax))
        if k == 3:
            for f in fails:
                print("  NO odd K4 in frame rows (%d,%d) cols (%d,%d)" % f)
        bd = [f for f in fails if (f[2], f[3]) == (0, k - 1)]
        mir = [f for f in fails if f[0] + f[1] == k - 1]
        print("  failing frames with columns (0,k-1): %d; with mirror rows r1+r2=k-1: %d" % (len(bd), len(mir)))
        print("  [%.1fs]" % (time.time() - t0), file=sys.stderr)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
