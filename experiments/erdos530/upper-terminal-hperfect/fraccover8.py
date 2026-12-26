"""The Mobius cover inequality on five rows, L(5,k), for every odd k >= 5.  See FRACCOVER8.md.

M(5,k): sites (r,c), 0 <= r < 5, 0 <= c < k, grid edges, closures (r,k-1)(4-r,0); weight k-2 on
rows 0 and 4, k on rows 1,2,3.  L(5,k): every odd-K4 subdivision K has weight >= D = (2k+2)k.
The note proves L(5,k) on paper.  This script tests its lemmas in exact integer arithmetic for odd
5 <= k <= 13 (it is a test of the proof, not a part of it):
  1. Lemmas 1-3 and the counting identity on seeded random odd-K4 subdivisions of M(3,k), M(5,k);
  2. the case analysis of §4 (one deep arc), as an exhaustive check over its integer parameters;
  3. L(5,k) and the three-row bound themselves, by fraccover3.verify_cover (unchanged).

Usage: python3 -IB fraccover8.py   (timings to stderr; stdout is deterministic)
"""
from collections import Counter
from heapq import heappop, heappush
from itertools import combinations, product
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
import fraccover3

KS = range(5, 14, 2)
PAIRS = list(combinations(range(4), 2))
FOUR = [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)]      # the three 4-cycles of K4


def path(K, i, j):
    return K[i, j] if i < j else K[j, i][::-1]


def cycle(K, idx):
    out = []
    for i, j in zip(idx, idx[1:] + idx[:1]):
        out += path(K, i, j)[:-1]
    return out


def lift(walk, h, k, start):
    """Lift a walk of M(h,k) to the strip {0..h-1} x Z; (R,C) lies over (R, C mod k) if C//k is
    even and over (h-1-R, C mod k) if C//k is odd."""
    out = [start]
    for v in walk[1:]:
        R, C = out[-1]
        r, c = divmod(v, k)
        step = [(r if C2 // k % 2 == 0 else h - 1 - r, C2) for C2 in (C - 1, C, C + 1) if C2 % k == c]
        step = [x for x in step if abs(x[0] - R) + abs(x[1] - C) == 1]
        assert len(step) == 1
        out.append(step[0])
    return out


def hv(lifted):
    """(horizontal, vertical) edge counts of a lifted walk."""
    h = sum(a[0] == b[0] for a, b in zip(lifted, lifted[1:]))
    return h, len(lifted) - 1 - h


def gaps(cyc, k):
    x = [0] * k
    for a, b in zip(cyc, cyc[1:] + cyc[:1]):
        a, b = sorted((a % k, b % k))
        if a != b:
            x[a if b == a + 1 else k - 1] += 1
    return x


def test_subdivision(K, h, k, adj, stats):
    """Assert every lemma of the note on one odd-K4 subdivision K (h = 3 or 5)."""
    D = 2 * k + 2 if h == 3 else (2 * k + 2) * k
    verts = {v for p in K.values() for v in p}
    edges = [(a, b) for p in K.values() for a, b in zip(p, p[1:])]
    assert all(b in adj[a] for a, b in edges) and len(edges) == len(verts) + 2
    X = sum(a % k != b % k for a, b in edges)
    V = len(edges) - X
    # (B1): the faces (triangles) are odd and cross each gap an odd number of times.
    for t in combinations(range(4), 3):
        c = cycle(K, t)
        assert len(set(c)) == len(c) and len(c) % 2 == 1 and all(x % 2 for x in gaps(c, k))
    # Lemma 1: one 4-cycle Q winds twice, the other two are null-homotopic.
    wind = []
    for q in FOUR:
        c = cycle(K, q)
        L = lift(c + c[:1], h, k, (c[0] // k, c[0] % k))
        assert L[-1][0] == L[0][0]
        wind.append(abs(L[-1][1] - L[0][1]))
    assert sorted(wind) == [0, 0, 2 * k]
    p, q, p2, q2 = FOUR[wind.index(2 * k)]
    Q = cycle(K, (p, q, p2, q2))
    assert min(gaps(Q, k)) >= 2
    outer = {v for v in verts if v // k in (0, h - 1)}
    m = len(outer)
    e = X - 2 * k
    w = len(verts) if h == 3 else k * len(verts) - 2 * m
    if h == 5:
        assert w - D == k * (e + V - 4) - 2 * m           # the counting identity
    if not outer:
        assert w >= D and h == 5
        stats["no outer site"] += 1
        stats["tight"] += w == D
        return
    assert outer <= set(Q)                                # Lemma 1, second part
    # Lemma 2: the lift of Q that touches row 0, and the arms.
    z = next(i for i, v in enumerate(Q) if v in outer)
    Q0 = Q[z:] + Q[:z] + [Q[z]]
    L = lift(Q0, h, k, (0, Q0[0] % k + (k if Q0[0] // k else 0)))
    row = {v: x[0] for v, x in zip(Q0, L)}
    rows = [x[0] for x in L]
    rho = max(rows)
    assert min(rows) == 0 and rho <= h - 2
    v = [sum({a, b} == {j - 1, j} for a, b in zip(rows, rows[1:])) for j in range(h)]
    XQ, VQ = hv(L)
    assert VQ == sum(v) and all(v[j] % 2 == 0 and (v[j] >= 2) == (j <= rho) for j in range(1, h))
    eQ = XQ - 2 * k
    assert eQ >= 0
    u, hor = 0, []
    pos = dict(zip(Q0, L))
    for a, b in ((p, p2), (q, q2)):
        arm = path(K, a, b)
        A = lift(arm, h, k, pos[arm[0]])
        ra, rb = row[arm[0]], row[arm[-1]]
        assert A[-1][0] == h - 1 - rb
        ha, va = hv(A)
        assert va >= abs(h - 1 - ra - rb) and ha + va >= 1
        hor.append(ha)
        u += ha + va
        for x in ((q, q2) if a == p else (p, p2)):        # both triangles on this arm
            half = lift(path(K, a, x) + path(K, x, b)[1:], h, k, pos[arm[0]])
            assert hv(half)[0] + ha >= k
    assert e == eQ + sum(hor) and e + V == eQ + VQ + u
    if h == 3:
        assert e + V >= 4 and w == 2 * k + e + V - 2 and w >= D
        stats["three rows"] += 1
        stats["tight"] += w == D
        return
    phi = VQ - 4 + u + eQ                                 # = e + V - 4
    if rho and v[1] == 2 and rho <= 2:
        HA = sum(a == b >= 1 for a, b in zip(rows, rows[1:]))
        assert m == 2 * k + eQ - HA + 1
        name = f"rho={rho}, v1=2"
    else:
        assert phi >= 4 and m <= 2 * k                    # Lemma 3
        name = "Lemma 3"
    assert k * phi >= 2 * m and w >= D
    stats[name] += 1
    stats["tight"] += w == D


def reroute(K, adj, rng, nv):
    """Delete one branch path of K, which leaves a theta graph, and join interior sites of two of
    its three paths by a random path; return the new odd-K4 subdivision or None."""
    i, j = rng.choice(PAIRS)
    s, t = [x for x in range(4) if x not in (i, j)]
    theta = [path(K, s, i) + path(K, i, t)[1:], path(K, s, j) + path(K, j, t)[1:], path(K, s, t)]
    rng.shuffle(theta)
    A, B, C = theta
    used = set(A) | set(B) | set(C)
    if len(A) < 3 or len(B) < 3:
        return None
    a = rng.choice(A[1:-1])
    goal = set(B[1:-1])
    top = rng.choice((1, 3, 10))
    cost = [rng.randint(1, top) for _ in range(nv)]
    dist, par, heap = {a: 0}, {}, [(0, a)]
    end = None
    while heap:
        d, x = heappop(heap)
        if d > dist[x]:
            continue
        if x in goal:
            end = x
            break
        for y in sorted(adj[x]):
            if y in used and y not in goal:
                continue
            nd = d + cost[y]
            if y not in dist or nd < dist[y]:
                dist[y], par[y] = nd, x
                heappush(heap, (nd, y))
    if end is None:
        return None
    new = [end]
    while new[-1] != a:
        new.append(par[new[-1]])
    new.reverse()
    ia, ib = A.index(a), B.index(end)
    # branches: 0 = common start, 1 = a, 2 = end, 3 = common end
    N = {(0, 1): A[:ia + 1], (1, 3): A[ia:], (0, 2): B[:ib + 1], (2, 3): B[ib:], (0, 3): C, (1, 2): new}
    for tri in combinations(range(4), 3):
        if len(cycle(N, tri)) % 2 == 0:
            return None
    return N


def column_member(h, k, a, c1, c2):
    """Row-pair loop at level a plus the segments of columns c1 < c2 between its two rows."""
    b = h - 1 - a
    loop = [a * k + c for c in range(k)] + [b * k + c for c in range(k)]
    P = [c1, c2, c1 + k, c2 + k]
    K = {(0, 1): loop[P[0]:P[1] + 1], (1, 2): loop[P[1]:P[2] + 1], (2, 3): loop[P[2]:P[3] + 1],
         (0, 3): (loop[P[3]:] + loop[:P[0] + 1])[::-1]}
    K[0, 2] = [r * k + c1 for r in range(a, b + 1)]
    K[1, 3] = [r * k + c2 for r in range(a, b + 1)]
    return K


def sample(h, k, tries, seed):
    adj, _, _ = ep2.mobius(h, k)
    rng = random.Random(seed)
    stats = Counter()
    seen = set()
    size = lambda K: sum(len(p) for p in K.values())
    K = None
    for step in range(tries):
        if step % 200 == 0:
            K = column_member(h, k, rng.randrange(h // 2), *sorted(rng.sample(range(k), 2)))
            bias = rng.choice((0, 1, 1, 2))
        else:
            N = reroute(K, adj, rng, h * k)
            if N is None or (size(N) > size(K) and rng.random() < bias * (size(N) - size(K)) / k):
                continue
            K = N
        key = frozenset(frozenset(e) for p in K.values() for e in zip(p, p[1:]))
        if key not in seen:
            seen.add(key)
            test_subdivision(K, h, k, adj, stats)
    return (f"M({h},{k}): {len(seen)} distinct odd-K4 subdivisions, all lemmas hold: "
          + ", ".join(f"{a} {b}" for a, b in sorted(stats.items())))


def arc_cases(k):
    """§4 with v_1 = 2 and rho in {1,2}: over all integer parameters allowed by the lemmas (up to
    the stated monotonicity), k*Phi >= 2m.  Points on the arc A_1 are listed in order; a,b,c are the
    horizontal lengths between consecutive ones, hal/hbe those of the arms 1-3 and 2-4."""
    count, least = 0, None
    for rho in (1, 2):
        base = 2 * rho - 4
        for n in range(5):
            for on in product(range(1, rho + 1), repeat=n):
                r = list(on) + [0] * (4 - n)
                need = [4 - r[0] - r[2], 4 - r[1] - r[3]]
                for hal, hbe in product(range(k + 1), repeat=2):
                    u = sum(x + y if x + y else 2 for x, y in zip(need, (hal, hbe)))
                    lens = [range(k + 1) if i < n - 1 else (0,) for i in range(3)]
                    for a, b, c in product(*lens):
                        if n >= 3 and (a + b + hal < k or (a + b + hal - k) % 2):
                            continue
                        if n == 4 and (b + c + hbe < k or (b + c + hbe - k) % 2):
                            continue
                        if n == 4 and a == c == 0 and need[0] and need[1] and hal == hbe == 0:
                            continue                      # a cycle of vertical edges
                        seg = (a, b, c)
                        deep = [i for i in range(n) if r[i] == 2]
                        if deep:                          # A_2 is a proper arc of the k-cycle row 2
                            inner = seg[deep[0]:deep[-1]]
                            if any(r[i] != 2 for i in range(deep[0], deep[-1] + 1)):
                                continue
                            if any(x == 0 for x in inner) or sum(inner) > k - 1:
                                continue
                        # e_Q = 0 and H_A = a+b+c are the worst case; m <= 2k as |O| = 2k
                        slack = k * (base + u) - 2 * min(2 * k, 2 * k - (a + b + c) + 1)
                        assert slack >= 0, (k, rho, r, hal, hbe, a, b, c)
                        count += 1
                        least = slack if least is None else min(least, slack)
    return f"one-arc cases, k={k}: {count} parameter tuples, least k*Phi - 2m = {least}"


def exact(h, k):
    adj, _, _ = ep2.mobius(h, k)
    weight = [1 if h == 3 else k - 2 * (v // k in (0, 4)) for v in range(h * k)]
    D = 2 * k + 2 if h == 3 else (2 * k + 2) * k
    limit, faces, pairs, bound = fraccover3.verify_cover(adj, weight, D)
    assert bound == D
    return (f"L({h},{k}) exact: cutoff={limit}, light odd cycles={faces}, pairs={pairs}, "
            f"least bound={bound} = D")


def run(job):
    t0 = time.time()
    out = job[0](*job[1:])
    print(f"{job[0].__name__}{job[1:]} took {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return out


if __name__ == "__main__":
    jobs = [(sample, h, k, 60000, 1000 * h + k) for k in KS for h in (3, 5)]
    jobs += [(arc_cases, k) for k in KS]
    jobs += [(exact, h, k) for k in KS for h in (3, 5)]
    with get_context("fork").Pool(min(4, os.cpu_count() or 1)) as pool:
        for line in pool.imap(run, jobs, chunksize=1):
            print(line, flush=True)
    print("ALL CHECKS PASSED")
