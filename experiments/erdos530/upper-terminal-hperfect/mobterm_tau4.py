"""P9u (MOBTERM_TAU3.md l.40 [open], task t-6069727e8b): tau_nhp of the full k=9 Moebius host
G[X] = ep2.embed_mobius(9, 9, 9, 5, 5, 30, 5).  MOBTERM_TAU2 §1 gives tau_nhp <= k-1 = 8.

Lower bound by the MOBTERM_TAU3 method (imported, nothing copied: targeted odd-K4 search, the 2k automorphisms of
M(k,k), ep3.check_atom_full certificates, domination onto H-sites), with one change: the exact MILP hitting set
(HiGHS took 190-270 s per round at k=9 and stalled at 7) is replaced by an exhaustive depth-first branch and bound
over the H-sites (find_hit).  Each round asks find_hit for <= target-1 H-sites hitting every witness so far; if it
returns one, the search looks for new odd K4s avoiding it; if it proves none exists, the bound tau_nhp >= target
follows (interior vertices are dominated by their path ends, asserted).

find_hit(M, s) [exhaustive]: if some mask is not yet hit, every hitting set contains one of its sites.  Branch on the
sites v1 < v2 < ... of the unhit mask with fewest allowed sites; branch i takes v_i and forbids v1..v_{i-1}
(the branches partition the hitting sets by their least element in that mask).  At depth 1 a single site must lie
in every unhit mask (AND of the masks).  So a None answer means no set of <= s sites hits all masks.

Deterministic (seed 1); timings on stderr only; refuses to run without assertions.
Run: python3 -B mobterm_tau4.py > mobterm_tau4.log
"""
import argparse
import random
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep                                          # noqa: E402
import ep2                                         # noqa: E402
import ep3                                         # noqa: E402
import mobterm_tau3 as t3                          # noqa: E402


def popcount(m):
    return bin(m).count("1")


def minimal(masks):
    """Inclusion-minimal masks (a set hitting these hits all)."""
    keep = []
    for m in sorted(set(masks), key=popcount):
        if not any(m & q == q for q in keep):
            keep.append(m)
    return keep


def find_hit(M, s):
    """A list of <= s sites hitting every mask of M, or None if there is none (exhaustive). Also the node count."""
    nodes = [0]

    def rec(unhit, forb, depth, chosen):
        nodes[0] += 1
        if not unhit:
            return chosen
        if depth == 0:
            return None
        if depth == 1:
            a = ~forb
            for m in unhit:
                a &= m
            if a == 0:
                return None
            b = a & -a
            return chosen + [b.bit_length() - 1]
        w = min(unhit, key=lambda m: popcount(m & ~forb))
        c = w & ~forb
        f = forb
        while c:
            b = c & -c
            c ^= b
            r = rec([m for m in unhit if not m & b], f, depth - 1, chosen + [b.bit_length() - 1])
            if r is not None:
                return r
            f |= b
        return None
    r = rec(M, 0, s, [])
    if r is not None:
        assert len(r) <= s and all(m & sum(1 << v for v in r) for m in M)
    return r, nodes[0]


def selftest():
    """find_hit against brute force on small random set systems."""
    from itertools import combinations
    rng = random.Random(7)
    for _ in range(300):
        n = rng.randint(4, 9)
        M = [sum(1 << v for v in rng.sample(range(n), rng.randint(1, 4))) for _ in range(rng.randint(1, 8))]
        for s in range(0, 5):
            brute = any(all(m & sum(1 << v for v in T) for m in M) for t in range(s + 1)
                        for T in combinations(range(n), t))
            assert (find_hit(minimal(M), s)[0] is not None) == brute


def run(k, tries, batch, target):
    t0 = time.time()
    rng = random.Random(1)
    adjH, idx, closure, place, paths, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    ix = {p: i for i, p in enumerate(sites)}
    hadj = ep.host_adj(sites, S, Dl)
    n = len(sites)
    E = sorted(paths)
    P = {e: [ix[p] for p in paths[e]] for e in E}
    nbrs = [[v for v in range(n) if hadj[u] >> v & 1] for u in range(n)]
    assert all((len(p) - 1) % 2 == 1 and len(p) - 1 >= 3 for p in P.values())
    pe = {frozenset(uv) for p in P.values() for uv in zip(p, p[1:])}
    assert pe == {frozenset((u, v)) for u in range(n) for v in nbrs[u]}
    assert all(len(nbrs[v]) == 2 for p in P.values() for v in p[1:-1])
    assert not any(hadj[u] & hadj[v] for u in range(n) for v in nbrs[u])
    site_of = {v: ix[place[v]] for v in place}
    owner = {g: e for e in E for g in P[e][1:-1]}
    assert len(site_of) + len(owner) == n
    col = {v: (v // k + v % k) % 2 for v in adjH}
    for u in adjH:
        for v in adjH[u]:
            assert (col[u] != col[v]) == (tuple(sorted((u, v))) not in closure)
    auts = t3.automorphisms(adjH, k)
    assert len(auts) == 2 * k
    ends = sorted({v for e in closure for v in e})
    print(f"k={k}: G[X]: {n} vertices, {len(E)} routed paths, path lengths >= 3 and odd; H-cycle parity = "
          f"number of closure edges mod 2 (asserted); {len(ends)} closure ends; |Aut| used: {len(auts)}")
    W, Wh, seen = [], [], set()
    hit, rounds = [], 0
    while True:
        rounds += 1
        dv = set(hit)
        adj = {v: {u for u in adjH[v] if u not in dv} for v in adjH if v not in dv}
        for _ in range(batch):
            r = t3.find_k4_targeted(adj, ends, tries, rng)
            assert r is not None, f"no odd K4 found avoiding H-vertices {sorted(hit)} in {tries} tries"
            for g in auts:
                Vh = {g[v] for v in r[0]}
                Eh = {frozenset(g[v] for v in e) for e in r[1]}
                U = set()
                for e in E:
                    if frozenset(e) in Eh:
                        U |= set(P[e])
                vs = tuple(sorted(U))
                if vs in seen:
                    continue
                typ, lens, cert = ep3.check_atom_full(sites, S, Dl, vs, hadj, holes_check=False)
                assert cert is not None, f"odd K4 with path lengths {lens} not certified"
                assert cert[3] == cert[4] + 1
                assert {v for v in place if site_of[v] in U} == Vh
                seen.add(vs)
                W.append(frozenset(vs))
                Wh.append((sorted(Vh), sorted(E.index(e) for e in E if frozenset(e) in Eh)))
        h, nodes = find_hit(minimal([sum(1 << v for v in b) for b, _ in Wh]), target - 1)
        print(f"round {rounds}: {len(W)} witnesses, hitting set of size <= {target - 1}: "
              f"{sorted(h) if h is not None else None} ({nodes} nodes), {time.time() - t0:.0f}s", file=sys.stderr)
        if h is None:
            break
        hit = h
    print(f"  {len(W)} certified non-h-perfect odd-K4 witnesses (w.x = alpha_w + 1 each), {rounds} rounds")
    masks = {v: sum(1 << i for i, w in enumerate(W) if site_of[v] in w) for v in place}
    for g, e in owner.items():
        mg = sum(1 << i for i, w in enumerate(W) if g in w)
        assert mg & ~masks[e[0]] == 0 and mg & ~masks[e[1]] == 0
    M = minimal([sum(1 << v for v in b) for b, _ in Wh])
    print(f"  {len(M)} inclusion-minimal H-site masks, sizes {min(map(popcount, M))}..{max(map(popcount, M))}")
    print(f"  exact (find_hit, {nodes} nodes): no set of {target - 1} H-sites meets every witness "
          f"(interior vertices dominated by their path ends) => tau_nhp >= {target}")
    print(f"  witnesses (H-vertices used; indices of H-edges in sorted(paths)):")
    for i, (b, es) in enumerate(Wh):
        print(f"    W{i}: H-vertices {b} edges {es}")
    print(f"k={k} done {time.time() - t0:.1f}s", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, default=9)
    ap.add_argument("--tries", type=int, default=20000)
    ap.add_argument("--batch", type=int, default=6)
    ap.add_argument("--target", type=int, default=8)
    a = ap.parse_args()
    if a.k < 3 or a.k % 2 == 0:
        ap.error("k must be odd and >= 3")
    if not 1 <= a.target <= a.k - 1:
        ap.error("--target must lie in 1..k-1")
    selftest()
    print("find_hit self-test against brute force on 300 random set systems: ok")
    run(a.k, a.tries, a.batch, a.target)


if __name__ == "__main__":
    main()
