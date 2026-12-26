"""MOBTERM_LK42 (Erdős #530, BOUND P9cf, t-05f1d7573b): the 39-vertex piece P of v = -24513 (MOBTERM_LK36) is
h-perfect, and tau_nhp(F) <= 64 for the L = 10 final graph F.

  1. [exact computation] the hypotheses of the edge lemma (MOBTERM_LK42.md section 1) hold for P with f = 20-29,
     e1 = 19-21, e2 = 28-30 (indices in increasing order of the 39 sites): 2-colouring, triangles, and a plane
     embedding of P - f, given by a rotation system, with exactly two odd faces.
  2. [exact computation] the row and edge claims in the proof of the lemma, on samples of P, and
     HSTAB = STAB (mobterm_lk30.hperfect_exact) for sampled induced subgraphs of P containing both triangles.
  3. [exact computation] every other atom of F - (T - v) through v is certified (mobterm_lk24.certify / mobterm_lk30).
  4. [exact computation] the finite facts for returning 20909 as well (section 3 of the note).
Imports are unchanged.  Run: python3 -IB mobterm_lk42.py > mobterm_lk42.log (timing on stderr).
"""
import random
import resource
import sys
import time
from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk36 as lk36     # noqa: E402
import mobterm_lk30 as lk30     # noqa: E402
import mobterm_lk24 as lk24     # noqa: E402
import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

T = lk36.T
V0, VH = -24513, 20909
F_, E1, E2 = (20, 29), (19, 21), (28, 30)


def edges_of(a):
    return [(x, y) for x in sorted(a) for y in sorted(a[x]) if x < y]


def adj(E):
    return {x: set(y) for x, y in lk24.adj_of(E).items()}


def induced(S, a):
    return {x: a[x] & S for x in S}


def colouring(a):
    """The 2-colouring of a connected graph (least vertex gets 0), or None if it is disconnected or not bipartite."""
    s = min(a)
    col, st = {s: 0}, [s]
    while st:
        x = st.pop()
        for y in a[x]:
            if y not in col:
                col[y] = 1 - col[x]
                st.append(y)
            elif col[y] == col[x]:
                return None
    return col if len(col) == len(a) else None


def faces(rot):
    """Face lengths of the rotation system rot (vertex -> cyclic tuple of its neighbours)."""
    nxt = {(x, y): (y, r[(r.index(x) + 1) % len(r)]) for x in rot for y in rot[x] for r in (rot[y],)}
    left, out = set(nxt), []
    while left:
        s = d = min(left)
        k = 0
        while True:
            left.discard(d)
            k += 1
            d = nxt[d]
            if d == s:
                break
        out.append(k)
    return sorted(out)


def lemma_applies(a, rot, f, e1, e2):
    """The hypotheses (L1)-(L3) of the edge lemma.  rot is a rotation system of a - f."""
    p, q = f
    if len({p, q, *e1, *e2}) != 6 or q not in a[p]:
        return False
    b = {x: set(a[x]) for x in a}
    for x, y in (e1, e2):
        if y not in b[x]:
            return False
        b[x].remove(y); b[y].remove(x)
    col = colouring(b)
    if col is None or any(col[x] != col[y] for x, y in (e1, e2)) or col[p] == col[q]:       # (L1)
        return False
    if not (set(e1) <= a[p] and set(e2) <= a[q]):                                           # (L2)
        return False
    g = {x: a[x] - ({p, q} - {x} if x in f else set()) for x in a}
    if any(len(rot[x]) != len(g[x]) or set(rot[x]) != g[x] for x in a):
        return False
    if len(lk24.components(g, set())) != 1:
        return False
    fs = faces(rot)
    m = len(edges_of(g))
    assert sum(fs) == 2 * m
    return len(a) - m + len(fs) == 2 and sum(k % 2 for k in fs) == 2                        # (L3)


def grid_rotation(a):
    """P - f drawn on the helical cylinder i -> (i mod 9, i // 9); 19-21 passes below 20 and 28-30 above 29."""
    rot = {}
    for x in a:
        order = [x - 9, x + 1, x + 9, x - 1]                    # up, right, down, left
        if x == 19:
            order.insert(2, 21)
        if x == 21:
            order.insert(3, 19)
        if x == 28:
            order.insert(1, 30)
        if x == 30:
            order.append(28)
        rot[x] = tuple(y for y in order if y in a[x] and {x, y} != set(F_))
    return rot


def all_rotations(g):
    V = sorted(g)
    opts = [[(n[0],) + r for r in permutations(n[1:])] for n in (sorted(g[x]) for x in V)]
    for c in product(*opts):
        yield dict(zip(V, c))


def controls():
    assert faces({0: (1, 2, 3), 1: (0, 3, 2), 2: (0, 1, 3), 3: (0, 2, 1)}) == [3, 3, 3, 3]
    # a bad K4 with exactly two one-coloured edges: 0-4-5-1 and 2-3 opposite, the other four paths of length 2
    K = adj([(0, 4), (4, 5), (5, 1), (2, 3)] + [e for i, (x, y) in enumerate(product((0, 1), (2, 3)))
                                                for e in ((x, 6 + i), (6 + i, y))])
    ok, _ = lk30.hperfect_exact(edges_of(K))
    assert not ok
    tried = 0
    E = edges_of(K)
    for f in E + [(y, x) for x, y in E]:
        g = {x: K[x] - (set(f) - {x} if x in f else set()) for x in K}
        for rot in all_rotations(g):
            for e1, e2 in permutations(E, 2):
                tried += 1
                assert not lemma_applies(K, rot, f, e1, e2)
    # the prism on the two triangles of P: accepted, and h-perfect
    R = adj([(19, 20), (20, 21), (19, 21), (28, 29), (29, 30), (28, 30), (19, 28), (20, 29), (21, 30)])
    assert lemma_applies(R, grid_rotation(R), F_, E1, E2) and lk30.hperfect_exact(edges_of(R))[0]
    print(f"controls: a bad K4 on {len(K)} vertices is not h-perfect, and none of the {tried} choices (f, e1, e2, "
          "rotation) satisfies the lemma; the prism on both triangles does, and is h-perfect")


def random_stable(a, rng, first=()):
    S = set(first)
    vs = sorted(a)
    rng.shuffle(vs)
    for x in vs:
        if not a[x] & S and rng.random() < 0.8:
            S.add(x)
    return S


def check_samples(a, rng):
    """Samples of the two steps of the proof, and of the conclusion."""
    p, q = F_
    # (A) rows of odd cycles through f
    cyc = 0
    while cyc < 2000:
        path = [p, q]                                           # random simple cycle through f
        while True:
            nx = [y for y in sorted(a[path[-1]]) if y not in path[1:] and (y != p or len(path) > 2)]
            if not nx:
                path = None
                break
            y = rng.choice(nx)
            if y == p:
                break
            path.append(y)
        if path is None or len(path) % 2 == 0:
            continue
        n = len(path)
        E = [frozenset((path[i], path[(i + 1) % n])) for i in range(n)]
        sp = [e for e in (E1, E2) if frozenset(e) in E]
        assert len(sp) == 1                                     # exactly one of e1, e2
        apex, other = (p, q) if sp[0] == E1 else (q, p)
        i = path.index(apex)
        c = path[i:] + path[:i]                                 # starts at the apex
        if c[1] != other:
            c = [c[0]] + c[:0:-1]
        j = min(c.index(x) for x in sp[0])                      # the end of e reached first from f
        assert c[1] == other and c[j + 1] in sp[0] and c[j] in a[apex]
        assert j % 2 == 1 or c[j + 1] in a[apex]
        M = c[1:j]                                              # f-side path without the end of e
        C1 = [apex] + c[j:]
        assert len(M) % 2 == 0 and all(M[k + 1] in a[M[k]] for k in range(0, len(M), 2))
        assert len(C1) % 2 == 1 and all(C1[k + 1] in a[C1[k]] for k in range(len(C1) - 1)) and C1[-1] in a[apex]
        assert other not in C1 and sorted(M + C1) == sorted(c)
        assert (len(C1) - 1) // 2 + len(M) // 2 == (n - 1) // 2
        cyc += 1
    # (B) S misses p, q and S' contains both: the component of p in S ^ S' (in P - f) misses q
    g = {x: a[x] - ({p, q} - {x} if x in F_ else set()) for x in a}
    pairs = 0
    while pairs < 2000:
        S2 = random_stable(g, rng, F_)
        S1 = random_stable({x: g[x] for x in g if x not in F_}, rng)
        D = next(c for c in lk24.components(induced(S1 ^ S2, g), set()) if p in c)
        assert q not in D
        for S in (S1 ^ D, S2 ^ D):
            assert not any(g[x] & S for x in S)
        assert {frozenset(S1 ^ D), frozenset(S2 ^ D)} != {frozenset(S1), frozenset(S2)}
        pairs += 1
    # (C) HSTAB = STAB on induced subgraphs
    core = {*E1, *E2, p, q}
    sizes = []
    for _ in range(12):
        S = set(core)
        while len(S) < 13:
            S.add(rng.choice(sorted(set().union(*(a[x] for x in S)) - S)))
        ok, cnt = lk30.hperfect_exact(edges_of(induced(S, a)))
        assert ok
        sizes.append(cnt)
    print(f"2. samples: {cyc} odd cycles through f (row = shorter odd cycle + matching rows, none using f); "
          f"{pairs} pairs S, S' (never adjacent);")
    print(f"   {len(sizes)} induced subgraphs of P on 13 vertices containing both triangles: HSTAB = STAB, "
          f"{min(sizes)}..{max(sizes)} stable sets")


def odd_holes(a):
    out = []
    for k in range(5, len(a) + 1, 2):
        for S in combinations(sorted(a), k):
            b = induced(set(S), a)
            if all(len(b[x]) == 2 for x in S) and len(lk24.components(b, set())) == 1:
                out.append(set(S))
    return out


def check_20909(U, nb):
    """Facts (F1)-(F4) of section 3, in G2 = F - (T - {-24513, 20909})."""
    u, v, b, c = 22628, 23774, 22055, 20336
    K = {20336, 20527, 20718, 20909, 21482, 21673, 22055}
    G2 = U - (T - {V0, VH})
    assert K | {u, v} <= G2 and v not in nb[u] and V0 not in K | {u, v}
    assert set().union(*(nb[x] & G2 for x in K)) - K == {u, v}                              # (F1)
    assert K & T == {VH}
    assert nb[b] & G2 - K == {u} and nb[VH] & G2 - K == {u} and nb[c] & G2 - K == {v}       # (F2)
    assert c in nb[b] and c in nb[VH]
    EA = edges_of(induced(K | {u, v}, nb))
    cnt = []
    for path, want in (((u, 1, 2, v), []), ((u, 1, v), [{1, u, v, c, b}, {1, u, v, c, VH}])):  # (F3), (F4)
        E = EA + list(zip(path, path[1:]))
        ok, n = lk30.hperfect_exact(E)
        H = odd_holes(adj(E))
        assert ok and len(H) == len(want) and all(h in H for h in want)
        cnt.append(n)
    print(f"4. G2 = F - (T - {{{V0}, {VH}}}), {len(G2)} sites: {{{u}, {v}}} (non-adjacent) separates {sorted(K)}")
    print(f"   from the rest; side + path of length 3: h-perfect ({cnt[0]} stable sets), no odd hole;")
    print(f"   side + path of length 2: h-perfect ({cnt[1]} stable sets), odd holes {{x,{u},z,{c},{v}}}, z = {VH}, {b}")


def main():
    t0 = time.time()
    controls()
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077 and len(T) == 66 and T <= U
    nb = defaultdict(set)
    for e in Efin:
        x, y = tuple(e)
        nb[x].add(y); nb[y].add(x)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}; |T| = {len(T)}")

    lk36.G.update(U=U, nb=nb)
    atoms = sorted(lk36.atoms_through(V0), key=len)
    big = atoms.pop()
    sites_P = sorted({x for e in big for x in e})
    assert len(sites_P) == 39 and len(big) == 64 and set(sites_P) & T == {V0} and sites_P[21] == V0
    ix = {x: i for i, x in enumerate(sites_P)}
    a = adj([(ix[x], ix[y]) for x, y in big])
    assert edges_of(a) == edges_of(adj([(ix[x], ix[y]) for x in sites_P for y in nb[x] & set(sites_P)]))
    assert not any(all(y in a[x] for x, y in combinations(q, 2)) for q in combinations(sorted(a), 4))
    rot = grid_rotation(a)
    assert lemma_applies(a, rot, F_, E1, E2)
    fs = faces(rot)
    print(f"1. P: 39 vertices, 64 edges, no K4 clique.  Edge lemma with f = 20-29 ({sites_P[20]}~{sites_P[29]}), "
          f"e1 = 19-21, e2 = 28-30:")
    print(f"   P - f is plane with {len(fs)} faces of lengths {fs}, two of them odd.  So P is h-perfect (section 1)")
    check_samples(a, random.Random(42))

    cls = defaultdict(int)
    for A in atoms:
        n = len({x for e in A for x in e})
        c = lk24.certify(A)
        if c is None:
            assert n <= lk30.EXACT_MAX and lk30.hperfect_exact(A)[0]
            c = "exact"
        cls[c] += 1
    print(f"3. other atoms of F - (T - v) through v = {V0}, all certified: {dict(sorted(cls.items()))}.  "
          f"So F - (T - v) is h-perfect: tau_nhp(F) <= {len(T) - 1}")
    check_20909(U, nb)
    print(f"SUMMARY: P is h-perfect; F - T' is h-perfect for T' = T - {{{V0}, {VH}}}, |T'| = {len(T) - 2}: "
          f"tau_nhp(F) <= {len(T) - 2}")
    print(f"time {time.time() - t0:.0f} s, peak RSS {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB",
          file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
