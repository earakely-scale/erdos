"""Rectangular Mobius hosts M(h,k), h != k: fractional and integral deletion numbers.  See FRACCOVER10.md.

M(h,k): sites (r,c), 0 <= r < h, 0 <= c < k (h, k odd), grid edges, closures (r,k-1)(h-1-r,0).
The proofs are in the note.  This script checks, exactly and without any solver:
  packing    §1: every column member and central translate (verify_k4), weights, loads, total c(h,k)
  integral   §3: for every T with min(h,k)-2 sites, an odd-face K4 of M(h,k) - T built as in the proof
  transversal §3: the bipartite graphs behind the upper bound
  hosts      §4: EP4's square host restricted to an induced odd subdivision of M(h,k)
  three      §2: k = 3, all odd-K4 subdivisions of M(5,3) enumerated; the exact value 18/13

Usage: python3 -IB fraccover10.py   (timings to stderr; stdout is deterministic)
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path
import os
import random
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ep2
import ep3
import ep4
import fraccover8 as F8


def layers(h, k):
    return [min(v // k, h - 1 - v // k) for v in range(h * k)]


def weights(h, k):
    """The integer layer weights w_0..w_n and D(h,k)."""
    n = h // 2
    w = [(k - 2) ** (n - 1 - d) * k ** d for d in range(n)]
    return w + w[-1:], (2 * k + 2) * k ** (n - 1)


def closed_form(h, k):
    return Fraction(k, 2) - Fraction(k * k, 2 * (k + 1)) * Fraction(k - 2, k) ** (h // 2)


def shift(v, h, k):
    r, c = divmod(v, k)
    return v + 1 if c + 1 < k else (h - 1 - r) * k


def sites_of(K):
    return {v for p in K.values() for v in p}


def orbit(K, h, k):
    """The 2k images of K under the strip shift (with multiplicity)."""
    out = []
    for _ in range(2 * k):
        out.append(K)
        K = {e: [shift(v, h, k) for v in p] for e, p in K.items()}
    assert K == out[0]
    return out


def central(h, k):
    """FRACCOVER5 §1's central translate in the middle three rows; branches U0, M0, B1, M1."""
    n = h // 2
    U, M, B = ([r * k + c for c in range(k)] for r in (n - 1, n, n + 1))
    return {(0, 1): [U[0], M[0]], (1, 2): [M[0], B[0], B[1]], (0, 2): [U[0]] + B[:0:-1],
            (0, 3): [U[0], U[1], M[1]], (1, 3): [M[0]] + M[:0:-1], (2, 3): [B[1], M[1]]}


def check_k4(adj, K):
    got = ep2.verify_k4(adj, K)          # subdivision, edges of H, four odd faces
    assert got is not None and got[0] == sites_of(K)
    return got[0]


# ------------------------------------------------------------------------------------------ §1
def packing(k):
    rows = []
    for h in range(3, 16, 2):
        adj, _, _ = ep2.mobius(h, k)
        n, lay, (w, D) = h // 2, layers(h, k), weights(h, k)
        fam = [[F8.column_member(h, k, a, *cc) for cc in combinations(range(k), 2)] for a in range(n)]
        fam.append(orbit(central(h, k), h, k))
        q = Fraction(k - 2, k)
        mass = [q ** a for a in range(n - 1)]
        r = Fraction(k) - 2 * sum(mass)
        assert r == k * q ** (n - 1)
        mass += [r / (2 * (k + 1)), r / (k + 1)]
        load = Counter()
        for f, m in zip(fam, mass):
            assert m > 0
            for K in f:
                S = check_k4(adj, K)
                assert sum(w[lay[v]] for v in S) == D
                for v in S:
                    load[v] += m / len(f)
        assert all(load[v] == 1 for v in adj) and len(load) == h * k
        total = sum(mass)
        assert total == closed_form(h, k) == Fraction(sum(w[x] for x in lay), D) < Fraction(k, 2)
        rows.append(f"{h}:{total}")
    return f"packing k={k}: loads 1, witness weights D, total c(h,k) for h = " + ", ".join(rows)


# ------------------------------------------------------------------------------------------ §3
def pool(m, seed=1):
    """Odd-face K4s of M(m,m) such that every (m-2)-set of sites misses one of them ((M) for m = 3, 5)."""
    adj, _, _ = ep2.mobius(m, m)
    rng = random.Random(seed)
    left = set(combinations(range(m * m), m - 2))
    out = []
    while left:
        K = F8.column_member(m, m, rng.randrange(m // 2), *sorted(rng.sample(range(m), 2)))
        for g in range(rng.randrange(2 * m)):
            K = {e: [shift(v, m, m) for v in p] for e, p in K.items()}
        for _ in range(12):
            S = check_k4(adj, K)
            hit = {T for T in left if S.isdisjoint(T)}
            if hit:
                left -= hit
                out.append((K, S))
            K = F8.reroute(K, adj, rng, m * m) or K
    return out


def lift_columns(K, h, k):
    """h < k: M(h,h) -> M(h,k), keeping columns 0..h-1; a closure runs through columns h..k-1."""
    out = {}
    for e, p in K.items():
        q = [p[0] // h * k + p[0] % h]
        for u, v in zip(p, p[1:]):
            (r, c), (s, d) = divmod(u, h), divmod(v, h)
            if {c, d} == {0, h - 1} and s == h - 1 - r:              # closure of M(h,h)
                step = [r * k + x for x in range(h, k)] if c else [s * k + x for x in range(k - 1, h - 1, -1)]
                q += step
            q.append(s * k + d)
        out[e] = q
    return out


def integral(h, k):
    m = min(h, k)
    adj, _, _ = ep2.mobius(h, k)
    wit = pool(m)
    count = 0
    lifted = []
    for K, S in wit:
        if h < k:
            L = lift_columns(K, h, k)
        else:
            L = {e: [v + (h - k) // 2 * k for v in p] for e, p in K.items()}
        lifted.append((S, check_k4(adj, L)))
    for T in combinations(range(h * k), m - 2):
        if h < k:                                                    # charge columns >= h to (r,h-1)
            small = {v // k * h + min(v % k, h - 1) for v in T}
        else:                                                        # keep the middle k rows
            small = {v - (h - k) // 2 * k for v in T} & set(range(k * k))
        assert len(small) <= m - 2
        big = next(B for S, B in lifted if S.isdisjoint(small))
        assert big.isdisjoint(T)
        count += 1
    return f"integral M({h},{k}): each of the {count} sets of {m - 2} sites misses a lifted odd-face K4 (pool {len(wit)})"


def bipartite(adj, gone, cut=frozenset()):
    col = {}
    for s in adj:
        if s in gone or s in col:
            continue
        col[s], todo = 0, [s]
        while todo:
            u = todo.pop()
            for v in adj[u]:
                if v in gone or (min(u, v), max(u, v)) in cut:
                    continue
                if v not in col:
                    col[v] = 1 - col[u]
                    todo.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def transversal():
    for h in range(3, 16, 2):
        for k in range(3, 16, 2):
            adj, _, clo = ep2.mobius(h, k)
            assert len(clo) == h and not bipartite(adj, set())
            assert bipartite(adj, set(), clo)
            assert bipartite(adj, set(range(h // 2 * k, h // 2 * k + k)))
    return "transversals: H minus its h closures and H minus its k middle sites are bipartite, odd 3 <= h,k <= 15"


# ------------------------------------------------------------------------------------------ §4
def hosts(K):
    adj, _, _, place, paths, S, Dl, _, _ = ep4.build(K)

    def route(u, v):
        return paths[u, v] if u < v else paths[v, u][::-1]

    out = []
    for t in range(3, K, 2):
        for h, k in ((t, K), (K, t)):
            hadj, _, _ = ep2.mobius(h, k)
            new = {}
            for u in hadj:
                for v in hadj[u]:
                    if u < v:
                        if h < k:                                    # the middle h rows of M(K,K)
                            p = [u + (K - h) // 2 * K, v + (K - h) // 2 * K]
                        else:                                        # columns 0..k-1 of M(K,K)
                            (r, c), (s, d) = divmod(u, k), divmod(v, k)
                            p = [r * K + c, s * K + d]
                            if {c, d} == {0, k - 1} and s == h - 1 - r:
                                p[1:1] = [r * K + x for x in range(k, K)] if c else [s * K + x for x in range(K - 1, k - 1, -1)]
                        P = [place[p[0]]]
                        for x, y in zip(p, p[1:]):
                            P += route(x, y)[1:]
                        assert len(P) % 2 == 0 and len(P) >= 6
                        new[u, v] = P
            big = (lambda u: u + (K - h) // 2 * K) if h < k else (lambda u: u // k * K + u % k)
            sites, delta = ep4.fast_check(new, {u: place[big(u)] for u in hadj}, S, Dl)
            assert delta == 4
            index = {s: i for i, s in enumerate(sites)}
            gadj = [0] * len(sites)                                 # bit masks
            for P in new.values():
                for x, y in zip(P, P[1:]):
                    gadj[index[x]] |= 1 << index[y]
                    gadj[index[y]] |= 1 << index[x]
            members = [F8.column_member(h, k, a, 0, k // 2) for a in range(h // 2)] + [central(h, k)]
            for M in members:
                W = {index[x] for p in M.values() for u, v in zip(p, p[1:]) for x in new[min(u, v), max(u, v)]}
                _, _, cert = ep3.check_atom_full(sites, S, Dl, sorted(W), gadj, holes_check=True)
                assert cert is not None and cert[3] == cert[4] + 1
            out.append(f"M({h},{k}) {len(sites)} sites, {len(members)} witnesses")
    return f"hosts inside EP4's k={K}: induced, routes odd and >= 5, sample witnesses certified: " + "; ".join(out)


# ------------------------------------------------------------------------------------------ §2
def all_k4(h, k):
    """Every odd-K4 subdivision of M(h,k) as (face, hub, three arms); each one is produced 4 times."""
    adj, _, _ = ep2.mobius(h, k)

    def cycles(path):
        last = path[-1]
        if len(path) >= 3 and len(path) % 2 and path[0] in adj[last] and path[1] < last:
            yield tuple(path)
        for v in sorted(adj[last]):
            if v > path[0] and v not in path:
                yield from cycles(path + [v])

    def arms(path, stop, used):
        """Paths from the hub to the face, inner sites outside `used`."""
        v = path[-1]
        if v in stop:
            yield path
        elif v not in used:
            for x in sorted(adj[v]):
                if x not in path:
                    yield from arms(path + [x], stop, used)

    for s in adj:
        for C in cycles([s]):
            pos = {v: i for i, v in enumerate(C)}
            for hub in adj:
                if hub in pos:
                    continue
                for x, y, z in combinations(sorted(adj[hub]), 3):
                    for A in arms([hub, x], pos, ()):
                        ua = set(A)
                        if y in ua or z in ua:
                            continue
                        for B in arms([hub, y], pos.keys() - ua, ua):
                            ub = ua | set(B)
                            if z in ub:
                                continue
                            for E in arms([hub, z], pos.keys() - ub, ub):
                                ends = sorted((pos[P[-1]], len(P) - 1) for P in (A, B, E))
                                (a, i), (b, j), (c, l) = ends
                                if (b - a + i + j) % 2 and (c - b + j + l) % 2 and (len(C) - c + a + l + i) % 2:
                                    yield C, hub, (A, B, E)


def light_witness(h):
    """k = 3: the middle triangle, hub (n-2,0), arms of lengths 2, 4, 4; it uses the middle five rows."""
    o = (h // 2 - 2) * 3
    K = {(0, 1): [6, 7], (1, 2): [7, 8], (0, 2): [6, 8],
         (0, 3): [6, 3, 0], (1, 3): [7, 10, 13, 14, 0], (2, 3): [8, 5, 2, 1, 0]}
    return {e: [v + o for v in p] for e, p in K.items()}


def three():
    out = []
    count = Counter(frozenset(C) | {x for A in arm for x in A} for C, _, arm in all_k4(3, 5))
    assert sum(count.values()) == 4 * 1800                           # the count posted in review of FRACCOVER9
    out.append("enumeration control M(3,5): 1800 odd-K4 subdivisions")
    for h in range(5, 16, 2):
        adj, _, _ = ep2.mobius(h, 3)
        lay, (w, D) = layers(h, 3), weights(h, 3)
        S = check_k4(adj, light_witness(h))
        assert 24 * sum(w[lay[v]] for v in S) == 23 * D
    out.append("k=3: the light witness has weight (23/24)D for odd 5 <= h <= 15, so L(h,3) fails")
    lay, cover = layers(5, 3), (1, 3, 4)
    total, profiles = 0, set()
    for C, _, arm in all_k4(5, 3):
        S = frozenset(C) | {x for A in arm for x in A}
        total += 1
        profiles.add(tuple(sum(lay[v] == d for v in S) for d in range(3)))
    assert total % 4 == 0
    assert min(sum(a * b for a, b in zip(cover, p)) for p in profiles) == 26
    adj, _, _ = ep2.mobius(5, 3)
    load, value = Counter(), Fraction(0)
    for K, m in ((light_witness(5), Fraction(6, 26)), (F8.column_member(5, 3, 0, 0, 1), Fraction(21, 26)),
                 (F8.column_member(5, 3, 1, 0, 1), Fraction(9, 26))):
        value += m
        for L in orbit(K, 5, 3):
            for v in check_k4(adj, L):
                load[v] += m / 6
    assert all(load[v] == 1 for v in adj)
    assert value == Fraction(sum(cover[x] for x in lay), 26) == Fraction(18, 13) > closed_form(5, 3) == Fraction(11, 8)
    out.append(f"M(5,3): {total // 4} odd-K4 subdivisions, {len(profiles)} layer profiles; "
               f"cover (1,3,4)/26 and packing both have value 18/13 > c(5,3) = 11/8")
    return "\n".join(out)


def run(job):
    t0 = time.time()
    out = job[0](*job[1:])
    print(f"{job[0].__name__}{job[1:]} took {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return out


if __name__ == "__main__":
    jobs = [(packing, k) for k in range(3, 14, 2)]
    jobs += [(integral, h, k) for h, k in ((3, 5), (3, 7), (3, 9), (5, 7), (5, 9), (5, 11),
                                           (5, 3), (7, 3), (9, 3), (7, 5), (9, 5))]
    jobs += [(transversal,)] + [(hosts, K) for K in (5, 7, 9)] + [(three,)]
    with get_context("fork").Pool(min(4, os.cpu_count() or 1)) as pool_:
        for line in pool_.imap(run, jobs, chunksize=1):
            print(line, flush=True)
    print("ALL CHECKS PASSED")
