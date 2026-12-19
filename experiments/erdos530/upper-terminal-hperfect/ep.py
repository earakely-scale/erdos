"""EP (Erdos #530, BOUND part P8, task t-96564474e9): packing vs cover for odd-K4
subdivisions in graphs induced by two recorded pairs (realize.py mode (b)).

Host: integer sites p_v, sums S = {s1, s2}, lengths D = {d1, d2};  uv is an edge iff
p_u + p_v in S or |p_u - p_v| in D  (induced.induced_edges, imported).

Atom (task definition): a vertex set U such that G[U] is a subdivision of K4 (four branch
vertices, six internally disjoint branch paths) whose four triangle faces are odd cycles.
The triangle-free atoms are the ones COVER/INDUCED care about (K4 itself and other atoms with
a triangle may be h-perfect); both classes are reported.

Enumeration (cap s on |U|): ESU (Wernicke 2006) over connected vertex sets, pruned by two
monotone properties of induced subgraphs -- max induced degree <= 3 and at most four vertices
of induced degree 3 -- so a pruned branch contains no atom.  A set is a candidate when every
induced degree is 2 or 3 and exactly four are 3.  Every candidate is then decided by
`check_atom`, which does NOT use the enumerator's adjacency: it recomputes G[U] from the sites,
walks the branch paths and tests the faces.  Triangle-free atoms are cross-checked with
cover.is_tf_odd_k4.

nu = max number of vertex-disjoint atoms, tau = min number of vertices meeting every atom,
both restricted to atoms with |U| <= s, by exact MILP (scipy HiGHS); the LP optimum
tau_f = nu_f is reported too.  The optimal packing and hitting set are logged and re-verified
(disjointness / every atom hit) with integer arithmetic, and integrality of the MILP solution
is checked.  tau is never claimed for atoms above the cap.

Stdlib + scipy; deterministic log; timing to stderr only; refuses to run without assertions.
"""
from itertools import combinations
from pathlib import Path
import random
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import induced                                   # noqa: E402  (imported, not copied)
from induced import family_b, induced_edges      # noqa: E402
from cover import family, is_tf_odd_k4           # noqa: E402

import numpy as np                               # noqa: E402
from scipy.optimize import milp, linprog, LinearConstraint, Bounds   # noqa: E402
from scipy.sparse import lil_matrix              # noqa: E402


# ----------------------------------------------------------------------------- hosts
def host_adj(sites, S, D):
    n = len(sites)
    assert len(set(sites)) == n
    adj = [0] * n
    for u, v in induced_edges(n, sites, set(S), set(D)):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def popcount(x):
    return bin(x).count("1")


# ----------------------------------------------------------------------------- enumeration
def enumerate_candidates(adj, s, node_cap=None):
    """All connected U (bitmask), |U| <= s, every induced degree in {2,3}, exactly four 3s."""
    n = len(adj)
    out = []
    nodes = 0

    def ok_add(U, degs, w):
        # degs: dict v -> induced degree in U; returns new degs or None if pruned
        nb = adj[w] & U
        dw = popcount(nb)
        if dw > 3:
            return None
        nd = dict(degs)
        nd[w] = dw
        x = nb
        while x:
            b = x & -x
            v = b.bit_length() - 1
            x ^= b
            nd[v] += 1
            if nd[v] > 3:
                return None
        if sum(1 for d in nd.values() if d == 3) > 4:
            return None
        return nd

    def extend(U, size, ext, nbhd, v, degs):
        nonlocal nodes
        nodes += 1
        if node_cap is not None and nodes > node_cap:
            raise OverflowError
        if size >= 5 and all(d in (2, 3) for d in degs.values()) and \
                sum(1 for d in degs.values() if d == 3) == 4:
            out.append(U)
        if size == s:
            return
        while ext:
            b = ext & -ext
            w = b.bit_length() - 1
            ext ^= b
            nd = ok_add(U, degs, w)
            if nd is None:
                continue
            # exclusive neighbourhood of w: neighbours > v not in U and not adjacent to U
            excl = adj[w] & ~U & ~nbhd & ~((1 << (v + 1)) - 1)
            extend(U | b, size + 1, ext | excl, nbhd | adj[w] | b, v, nd)

    for v in range(n):
        ext = adj[v] & ~((1 << (v + 1)) - 1)
        extend(1 << v, 1, ext, adj[v] | (1 << v), v, {v: 0})
    return out, nodes


# ----------------------------------------------------------------------------- independent check
def check_atom(sites, S, D, vs):
    """Recompute G[vs] from sites; return (is_odd_k4_subdivision, triangle_free, path_lengths)."""
    vs = sorted(vs)
    k = len(vs)
    Sset, Dset = set(S), set(D)
    nb = {v: set() for v in vs}
    for u, v in combinations(vs, 2):
        if sites[u] + sites[v] in Sset or abs(sites[u] - sites[v]) in Dset:
            nb[u].add(v)
            nb[v].add(u)
    deg = {v: len(nb[v]) for v in vs}
    br = [v for v in vs if deg[v] == 3]
    if len(br) != 4 or any(deg[v] not in (2, 3) for v in vs):
        return False, False, None
    length, seen_internal = {}, set()
    for a in br:
        for t in sorted(nb[a]):
            prev, cur, L, inner = a, t, 1, []
            while deg[cur] == 2:
                inner.append(cur)
                nxt = [u for u in nb[cur] if u != prev]
                assert len(nxt) == 1
                prev, cur, L = cur, nxt[0], L + 1
            if cur == a:
                return False, False, None
            key = frozenset((a, cur))
            if key in length:
                if length[key][0] != L or length[key][1] != frozenset(inner):
                    return False, False, None          # two parallel paths
            else:
                if seen_internal & set(inner):
                    return False, False, None
                seen_internal |= set(inner)
                length[key] = (L, frozenset(inner))
    if len(length) != 6 or len(seen_internal) + 4 != k:
        return False, False, None
    # connected through the six paths: four branch vertices, all pairs present -> K4 subdivision
    faces_odd = all((length[frozenset((p, q))][0] + length[frozenset((q, r))][0]
                     + length[frozenset((p, r))][0]) % 2
                    for p, q, r in combinations(br, 3))
    tri_free = not any(nb[u] & nb[v] for u in vs for v in nb[u])
    lens = sorted(length[frozenset(e)][0] for e in combinations(br, 2))
    return faces_odd, tri_free, lens


def sub_adj(adj, vs):
    idx = {v: i for i, v in enumerate(vs)}
    a = [0] * len(vs)
    for v in vs:
        for u in vs:
            if adj[v] >> u & 1:
                a[idx[v]] |= 1 << idx[u]
    return a


def atoms_of(sites, S, D, s, node_cap=None):
    adj = host_adj(sites, S, D)
    cands, nodes = enumerate_candidates(adj, s, node_cap)
    allat, tf = [], []
    for U in cands:
        vs = [v for v in range(len(sites)) if U >> v & 1]
        odd, trif, lens = check_atom(sites, S, D, vs)
        if not odd:
            continue
        allat.append(tuple(vs))
        if trif:
            assert is_tf_odd_k4(sub_adj(adj, vs)), vs     # cross-check with cover.py
            tf.append(tuple(vs))
        else:
            assert not is_tf_odd_k4(sub_adj(adj, vs))
    return adj, sorted(allat), sorted(tf), nodes


# ----------------------------------------------------------------------------- nu, tau
def solve_pack_cover(n, atoms):
    """Exact nu, tau (MILP) and tau_f (LP); returns certificates."""
    if not atoms:
        return 0, 0, 0.0, [], []
    m = len(atoms)
    A = lil_matrix((m, n))
    for i, at in enumerate(atoms):
        for v in at:
            A[i, v] = 1
    A = A.tocsr()
    # tau: min sum x, A x >= 1, x binary
    r = milp(c=np.ones(n), constraints=LinearConstraint(A, lb=np.ones(m), ub=np.inf),
             integrality=np.ones(n), bounds=Bounds(0, 1))
    assert r.status == 0
    x = [int(round(t)) for t in r.x]
    assert all(abs(t - xi) < 1e-6 for t, xi in zip(r.x, x))
    hit = [v for v in range(n) if x[v]]
    # nu: max sum y, A^T y <= 1
    r2 = milp(c=-np.ones(m), constraints=LinearConstraint(A.T.tocsr(), lb=-np.inf, ub=np.ones(n)),
              integrality=np.ones(m), bounds=Bounds(0, 1))
    assert r2.status == 0
    y = [int(round(t)) for t in r2.x]
    assert all(abs(t - yi) < 1e-6 for t, yi in zip(r2.x, y))
    pack = [atoms[i] for i in range(m) if y[i]]
    r3 = linprog(c=np.ones(n), A_ub=-A, b_ub=-np.ones(m), bounds=(0, 1), method="highs")
    assert r3.status == 0
    # integer re-verification of certificates
    hs = set(hit)
    assert all(hs & set(at) for at in atoms)
    used = set()
    for at in pack:
        assert not used & set(at)
        used |= set(at)
    assert len(pack) <= len(hit)
    return len(pack), len(hit), r3.fun, pack, hit


# ----------------------------------------------------------------------------- fold cover
def fold_params(S, D):
    """Centre c = s1/2 (kept as 2c = s1, integers only) and the fold bandwidth B."""
    s1 = min(S)
    B = max(list(D) + [abs(s - s1) for s in S])
    return s1, B


def fold(sites, s1):
    """2 f(p) = |2p - s1|  (f = distance to the reflection centre s1/2)."""
    return [abs(2 * p - s1) for p in sites]


def fold_cover(sites, S, D, atoms, adj):
    """Greedy of the [paper proof]: returns (disjoint atoms, cover, max window size).
    Verifies with integers that every edge moves f by <= B and that the cover hits all atoms."""
    s1, B = fold_params(S, D)
    f2 = fold(sites, s1)
    n = len(sites)
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u] >> v & 1:
                assert abs(f2[u] - f2[v]) <= 2 * B
    wmax = max(sum(1 for x in f2 if r - 2 * B < x <= r) for r in set(f2))
    left = sorted(atoms, key=lambda a: max(f2[v] for v in a))
    chosen, cover = [], set()
    while left:
        a = left[0]
        r = max(f2[v] for v in a)
        win = {v for v in range(n) if r - 2 * B < f2[v] <= r}
        chosen.append(a)
        cover |= win
        left = [b for b in left if not set(b) & win]
        assert all(min(f2[v] for v in b) > r for b in left)
    assert all(set(a) & cover for a in atoms)
    for i, a in enumerate(chosen):
        for b in chosen[:i]:
            assert not set(a) & set(b)
    assert len(cover) <= len(chosen) * wmax <= len(chosen) * 2 * B
    return chosen, sorted(cover), wmax, B


# ----------------------------------------------------------------------------- driver
def fmt_set(sites, vs):
    return "{" + ",".join(str(sites[v]) for v in sorted(vs, key=lambda v: sites[v])) + "}"


def analyse(log, name, sites, S, D, s, node_cap=None, certs=True):
    t0 = time.time()
    try:
        adj, al, tf, nodes = atoms_of(sites, S, D, s, node_cap)
    except OverflowError:
        log(f"{name}: s={s}: enumeration node cap {node_cap} reached -- no values claimed")
        return None
    n = len(sites)
    Delta = max(map(popcount, adj))
    row = {}
    for cls, ats in (("all", al), ("tf", tf)):
        nu, tau, tauf, pack, hit = solve_pack_cover(n, ats)
        ch, cov, w, B = fold_cover(sites, S, D, ats, adj) if ats else ([], [], 0, fold_params(S, D)[1])
        assert nu >= len(ch) and tau <= len(cov) and nu <= tau
        row[cls] = (len(ats), nu, tau, tauf)
        log(f"{name} [{cls}] n={n} Delta={Delta} cap s={s}: atoms(|U|<=s)={len(ats)} "
            f"nu={nu} tau={tau} tau_f={tauf:.4f}  | fold B={B} w={w} greedy: {len(ch)} disjoint, "
            f"cover {len(cov)} <= {len(ch)}*w")
        if certs and ats:
            log(f"    packing (sites): " + " ".join(fmt_set(sites, a) for a in pack))
            log(f"    hitting set (sites): {fmt_set(sites, hit)}")
    print(f"{name} s={s}: {nodes} ESU nodes, {time.time() - t0:.1f} s", file=sys.stderr)
    return row


def lane_shift(sites, S, k):
    """Shift sites below s1/2 by +k and sites above by -k (sum edges kept, lengths may change)."""
    s1 = min(S)
    return [p + k if 2 * p < s1 else p - k for p in sites]


def main():
    out = []

    def log(s=""):
        print(s, flush=True)
        out.append(s)

    log("# EP (t-96564474e9): nu vs tau for induced odd-K4 subdivisions, two-pair hosts")
    log("Atom = vertex set U, G[U] a K4 subdivision with four odd triangle faces; [tf] = triangle-free atoms.")
    log("All nu/tau values are [exact computation] restricted to atoms with |U| <= s (the cap shown).")
    log()
    log("## Part 1: B_m alone (INDUCED.md family, sums 9m+5, 9m+8, lengths 3m+2, 1)")
    for m in range(1, 7):
        sites, S, D = family_b(m)
        analyse(log, f"B_{m} S={S} D={D}", sites, S, D, len(sites))
    log()
    log("## Part 2: interval hosts [1, s2+2] with the parameters of B_m")
    for m, caps in ((1, (10, 14, 18)), (2, (10, 12, 14)), (3, (8, 10)), (4, (8,))):
        _, S, D = family_b(m)
        sites = list(range(1, max(S) + 3))
        for s in caps:
            analyse(log, f"[1,{max(S) + 2}] S={S} D={D}", sites, S, D, s, certs=(s == caps[-1]))
    log()
    log("## Part 3: unions of lane-shifted copies of B_m (sites < s1/2 moved +k, sites > s1/2 moved -k)")
    for m, ks in ((1, (0, 2, 4, 6, 8)), (2, (0, 3, 6, 9)), (2, (0, 1, 2, 3)), (3, (0, 4, 8))):
        b, S, D = family_b(m)
        sites = sorted({p for k in ks for p in lane_shift(b, S, k)})
        s = 2 * m + 6
        analyse(log, f"B_{m} shifts {list(ks)} S={S} D={D}", sites, S, D, s)
    log()
    log("## Part 4: seeded hill-climb on site sets in a window, reward (tau - nu, #tf atoms), tf class")
    for m, W, seed, steps, start in ((1, 30, 1, 60, "B"), (1, 40, 3, 150, "I"), (2, 36, 2, 100, "B")):
        b, S, D = family_b(m)
        s = 2 * m + 6
        rng = random.Random(seed)
        cur = sorted(set(b)) if start == "B" else list(range(1, max(S) + 3))
        lo, hi = min(S) // 2 - W // 2, min(S) // 2 + W // 2

        def score(st):
            adj, al, tf, _ = atoms_of(st, S, D, s)
            nu, tau, _, _, _ = solve_pack_cover(len(st), tf)
            return (tau - nu, len(tf))

        best = score(cur)
        for _ in range(steps):
            cand = set(cur)
            p = rng.randint(lo, hi)
            if p in cand and len(cand) > 8:
                cand.discard(p)
            else:
                cand.add(p)
            cand = sorted(cand)
            sc = score(cand)
            if sc >= best:
                cur, best = cand, sc
        log(f"m={m} start {start} window [{lo},{hi}] seed {seed}, {steps} steps: best sites {cur}")
        analyse(log, f"climb m={m}", cur, S, D, s)
    log()
    log("Every row: tau <= |fold cover| <= (#greedy disjoint atoms) * w <= nu * 2B  (asserted).")
    return out


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
