"""The Mobius cover inequality L(h,k) for all odd h >= 3 and k >= 5.  See FRACCOVER9.md.

M(h,k): sites (r,c), 0 <= r < h, 0 <= c < k, grid edges, closures (r,k-1)(h-1-r,0).  With
s = (h-1)/2 and level l = min(r, h-1-r), a site weighs (k-2)^a k^(s-1-a), a = max(0, s-1-l).
L(h,k): every odd-K4 subdivision K has weight >= D = (2k+2) k^(s-1).  The note proves on paper
    B(h,k):  w(K) >= D + (k-2)^(s-1) f(K),   f(K) >= 0 defined in its section 1.
This script tests the proof in exact integer arithmetic (it is not a part of it):
  1. every lemma on seeded random odd-K4 subdivisions (a sample, not an enumeration): (W), (R),
     Lemma 4, the push and its odd K4, the three chord moves, the contact bound, the three-row base, and B(h,k);
  2. L(h,k) itself, by fraccover3.verify_cover (unchanged).

Usage: python3 -IB fraccover9.py   (timings to stderr; stdout is deterministic)
"""
from collections import Counter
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
import fraccover3
from fraccover8 import FOUR, column_member, cycle, hv, lift, path, reroute

SAMPLES = [(9, 11), (7, 11), (9, 9), (7, 9), (11, 7), (9, 7), (7, 7), (9, 5), (7, 5),
           (5, 11), (5, 9), (5, 7), (5, 5), (3, 11), (3, 9), (3, 7), (3, 5)]
EXACT = [(9, 7), (7, 11), (9, 5), (7, 9), (7, 7), (7, 5), (5, 7)]


def weights(h, k):
    s = h // 2
    out = []
    for v in range(h * k):
        a = max(0, s - 1 - min(v // k, h - 1 - v // k))
        out.append((k - 2) ** a * k ** (s - 1 - a))
    return out, (2 * k + 2) * k ** (s - 1)


def make(parts):
    """K4 subdivision with branch sites named 0..3 from (i, j, path from i to j) triples."""
    return {(min(i, j), max(i, j)): (p if i < j else p[::-1]) for i, j, p in parts}


class Sub:
    """An odd-K4 subdivision of M(h,k) with Q, its lift from row 0 and its arms."""

    def __init__(self, K, h, k, adj):
        self.K, self.h, self.k, self.adj = K, h, k, adj
        self.sites = {v for p in K.values() for v in p}
        edges = [(a, b) for p in K.values() for a, b in zip(p, p[1:])]
        assert all(b in adj[a] for a, b in edges)
        assert len(K) == 6 and len(edges) == len(self.sites) + 2 == len({frozenset(e) for e in edges})
        ends = [{p[0] for (i, j), p in K.items() if i == x} | {p[-1] for (i, j), p in K.items() if j == x}
                for x in range(4)]
        assert all(len(e) == 1 for e in ends) and len(set().union(*ends)) == 4
        for t in combinations(range(4), 3):
            c = cycle(K, t)
            assert len(set(c)) == len(c) and len(c) % 2 == 1
        self.edges = {frozenset(e) for e in edges}
        self.outer = {v for v in self.sites if v // k in (0, h - 1)}
        self.w = sum(weights(h, k)[0][v] for v in self.sites)
        self.D = weights(h, k)[1]
        self.f2 = 0
        if self.outer:
            self.unroll()

    def point(self, x):
        """Strip point (r, C) with C mod 2k -> site."""
        r, C = x
        C %= 2 * self.k
        return (r if C < self.k else self.h - 1 - r) * self.k + C % self.k

    def tau(self, x):
        return self.h - 1 - x[0], (x[1] + self.k) % (2 * self.k)

    def unroll(self):
        h, k, K = self.h, self.k, self.K
        for cyc in FOUR:
            c = cycle(K, cyc)
            L = lift(c + c[:1], h, k, (c[0] // k, c[0] % k))
            if L[-1] != L[0]:
                assert abs(L[-1][1] - L[0][1]) == 2 * k
                break
        else:
            raise AssertionError
        assert self.outer <= set(c)
        z = next(i for i, v in enumerate(c) if v in self.outer)
        r0 = L[z][0]
        if r0 != 0:                                       # use the other lift
            assert r0 == h - 1
            L = [(h - 1 - r, C + k) for r, C in L]
        self.cyc = cyc                                    # p, q, p', q' in order on Q
        self.Q = c
        self.L = [(r, C % (2 * k)) for r, C in L[:-1]]
        self.at = {x: i for i, x in enumerate(self.L)}
        n = self.n = len(c)
        assert all(self.point(x) == v for x, v in zip(self.L, c)) and len(self.at) == n
        self.where = {v: i for i, v in enumerate(c)}
        self.bpos = [self.where[path(K, x, cyc[(i + 1) % 4])[0]] for i, x in enumerate(cyc)]
        assert self.bpos[0] == 0 and self.bpos == sorted(self.bpos)
        self.rows = [x[0] for x in self.L]
        assert min(self.rows) == 0 and max(self.rows) <= h - 2
        ok = [i for i in range(n) if self.rows[i] == 0]
        assert len(ok) == len(self.outer)
        self.m = len(ok)
        self.v1 = sum({self.rows[i - 1], self.rows[i]} == {0, 1} for i in range(n))
        self.sigma = self.v1 // 2
        XQ, self.VQ = hv(L)
        self.eQ = XQ - 2 * k
        self.mu0 = sum(self.rows[i] == 0 for i in self.bpos)
        self.H1 = sum(self.rows[i - 1] == self.rows[i] >= 1 for i in range(n))
        # arms, lifted from their end on this lift of Q to the other lift
        self.arms = []
        for a in (0, 1):
            arm = path(K, cyc[a], cyc[a + 2])
            A = lift(arm, h, k, self.L[self.bpos[a]])
            A2 = [(r, C % (2 * k)) for r, C in A]
            assert self.tau(A2[-1]) == self.L[self.bpos[a + 2]]
            self.arms.append((arm, A2) + hv(A))
        self.inner = {v: a for a in (0, 1) for v in self.arms[a][0][1:-1]}
        assert not self.outer & set(self.inner)
        # f: best (2f, kind, index list along Q)
        best = (0, 0, [])
        if self.sigma == 0:
            runs = [[(self.bpos[0] + i) % n for i in range(n)] * 2]
        else:
            runs = []
            for i in range(n):
                if self.rows[i] == 0 and self.rows[i - 1] != 0:
                    run = [i]
                    while self.rows[(run[-1] + 1) % n] == 0:
                        run.append((run[-1] + 1) % n)
                    assert len(run) >= 2
                    runs.append(run)
            assert len(runs) == self.sigma
        B = set(self.bpos)
        for run in runs:
            cut = [i for i, x in enumerate(run) if x in B or (self.sigma and i in (0, len(run) - 1))]
            for a, b in zip(cut, cut[1:]):
                best = max(best, (2 * (b - a + 1 - k), 1, run[a:b + 1]))
            for a, b in zip(cut, cut[2:]):
                assert run[a] != run[b]
                best = max(best, (2 * (b - a + 1) - 3 * k, 2, run[a:b + 1]))
        self.f2, self.kind, self.Z = best

    def chain(self, i, j):
        """Sites of Q from index i forward to index j."""
        out = [self.Q[i]]
        while i != j:
            i = (i + 1) % self.n
            out.append(self.Q[i])
        return out


def assemble(Qnew, arms, h, k, adj):
    """Subdivision from a cycle (list of sites) and two arms with alternating ends on it."""
    pos = {v: i for i, v in enumerate(Qnew)}
    assert len(pos) == len(Qnew)
    marks = sorted([(pos[a[e]], t) for t, a in enumerate(arms) for e in (0, -1)])
    assert [t for _, t in marks] in ([0, 1, 0, 1], [1, 0, 1, 0]) and len({i for i, _ in marks}) == 4
    idx = [i for i, _ in marks]
    name = {Qnew[i]: x for x, i in enumerate(idx)}
    parts = []
    for x in range(4):
        i, j = idx[x], idx[(x + 1) % 4]
        parts.append((x, (x + 1) % 4, Qnew[i:j + 1] if i < j else Qnew[i:] + Qnew[:j + 1]))
    parts += [(name[a[0]], name[a[-1]], a) for a in arms]
    return Sub(make(parts), h, k, adj)


def chord_moves(S):
    """Yield (name, new subdivision, t) for the chords (0,x)(1,x) of section 3."""
    n, k, h = S.n, S.k, S.h
    w0 = weights(h, k)[0][0]
    Z = set(S.Z)
    inside = set(S.Z[1:-1])
    for i in range(n):
        if S.rows[i]:
            continue
        x = S.L[i]
        y = (1, x[1])
        v, g = S.Q[i], S.point(y)
        if g not in S.sites or frozenset((v, g)) in S.edges:
            continue
        if y in S.at:                                     # (A) both ends on this lift of Q
            j = S.at[y]
            for a, b in ((i, j), (j, i)):                 # the piece without inner branch sites
                R = S.chain(a, b)[1:-1]
                ri = [S.where[z] for z in R]
                if not set(ri) & set(S.bpos):
                    break
            else:
                raise AssertionError
            rest = S.chain(b, a)
            t = len(Z & set(ri))
            yield "A", assemble(rest, [A[0] for A in S.arms], h, k, S.adj), t
        elif i in inside and g in S.inner:                # (B)/(C) an arm below the interior of Z
            a = S.inner[g]
            arm = S.arms[a][0]
            if S.arms[a][1][arm.index(g)] != y:           # met by the other lift: turn it round
                arm = arm[::-1]
            jp = S.where[arm[0]]
            other = S.arms[1 - a][0]
            for fwd in (True, False):
                R = S.chain(i, jp) if fwd else S.chain(jp, i)
                if not {S.where[z] for z in R[1:-1]} & set(S.bpos):
                    break
            else:
                raise AssertionError
            cutat = arm.index(g)
            t = S.Z.index(i)
            if S.where[R[1 if fwd else -2]] != S.Z[t - 1]:
                t = len(S.Z) - 1 - t
            if S.kind == 2 and jp in inside:              # the arm of the middle branch site
                assert S.rows[jp] == 0
                gap = abs(S.Z.index(i) - S.Z.index(jp))
                N = assemble(S.Q, [[v] + arm[cutat:], other], h, k, S.adj)
                assert N.w <= S.w - gap * w0
                yield "C", N, 0
            elif jp in Z:
                N = assemble(S.Q, [[v] + arm[cutat:], other], h, k, S.adj)
                yield "C", N, t
            else:
                keep = S.chain(jp, i) if fwd else S.chain(i, jp)
                back = arm[1:cutat + 1]                   # after p, up to g
                Qn = keep + back[::-1] if fwd else keep + back
                yield "B", assemble(Qn, [arm[cutat:], other], h, k, S.adj), t


def push(S, adj2):
    """Section 2: the odd K4 inside the image of S in M(h-2,k)."""
    h, k = S.h, S.k
    down = lambda x: (min(max(x[0], 1), h - 2) - 1, x[1])
    C = []
    for x in S.L:
        if not C or C[-1] != down(x):
            C.append(down(x))
    if C[-1] == C[0]:
        C.pop()
    on = set(C)
    assert len(on) == len(C)
    tau = lambda x: (h - 3 - x[0], (x[1] + k) % (2 * k))
    off = {tau(x) for x in C}
    assert not on & off
    site = lambda x: (x[0] if x[1] < k else h - 3 - x[0]) * k + x[1] % k
    arms = []
    for _, A, _, _ in S.arms:
        P = [down(x) for x in A]
        P = [x for i, x in enumerate(P) if i == 0 or P[i - 1] != x]
        j = next(i for i, x in enumerate(P) if x in off)
        i = max(i for i in range(j) if P[i] in on)
        arms.append([site(x) for x in P[i:j + 1]])
    N = assemble([site(x) for x in C], arms, h - 2, k, adj2)
    image = {(min(max(v // k, 1), h - 2) - 1) * k + v % k for v in S.sites}
    assert N.sites <= image
    return N, image


def lemma4(S, stats):
    """Lemma 4 for the maximising Z (f > 0), with the horizontal lengths in its proof counted directly."""
    n, k, e, Z = S.n, S.k, S.eQ, S.Z
    nz = len(Z)
    arc = [(Z[-1] + i) % n for i in range(n - nz + 2)]    # Q outside Z, from the end of Z to its start
    assert arc[-1] == Z[0]
    H, marks = 0, []                                      # horizontal length so far; (length, arm)
    for a, i in enumerate(arc):
        H += a > 0 and S.rows[arc[a - 1]] == S.rows[i]
        if i in S.bpos:
            marks.append((H, S.bpos.index(i) % 2))
    assert H == 2 * k + e - (nz - 1)
    hor = [A[2] for A in S.arms]
    if S.kind == 1:
        assert S.f2 == 2 * (nz - k) == 2 * (k + 1 + e - H)
        assert len(marks) == 4 and marks[0][1] == marks[2][1] != marks[1][1] == marks[3][1]
        for x in (0, 1):                                  # s1 + s2 and s2 + s3
            assert marks[x + 2][0] - marks[x][0] >= k - hor[marks[x][1]]
        assert H >= k - min(hor) and S.f2 <= 2 * (e + 1 + min(hor))
        stats["lemma 4.1"] += 1
        if hor == [0, 0]:
            assert H >= k + 1 and S.f2 <= 2 * e
            stats["lemma 4.2"] += 1
    else:
        assert S.kind == 2 and S.f2 == 2 * nz - 3 * k
        assert len(marks) == 3 and marks[0][1] == marks[2][1] != marks[1][1]
        ho = hor[marks[0][1]]                             # the arm joining the outer two
        assert H >= marks[2][0] - marks[0][0] >= k - ho
        assert S.f2 <= 2 * (e + max(0, ho - 1))
        stats["lemma 4.3"] += 1


def test(K, h, k, adj, adj2, stats):
    S = Sub(K, h, k, adj)
    wt, D = weights(h, k)
    w0 = wt[0]
    assert 2 * (S.w - D) >= w0 * S.f2                     # B(h,k)
    stats["tight"] += S.w == D
    stats["f>0"] += S.f2 > 0
    stats["f>0 tight"] += S.f2 > 0 and 2 * (S.w - D) == w0 * S.f2
    if not S.outer:
        stats["no outer site"] += 1
        return
    (_, _, ha, va), (_, _, hb, vb) = S.arms
    ua, ub = ha + va, hb + vb
    for i, x in enumerate(S.bpos):                        # (R)
        if S.rows[x] == 0:
            assert S.sigma == 0 or S.rows[x - 1] == S.rows[(x + 1) % S.n] == 0
            arm = S.arms[i % 2][0]
            u, v = arm[:2] if i < 2 else arm[:-3:-1]
            assert u == S.Q[x] and abs(u // k - v // k) == 1 and u % k == v % k
    if S.f2 > 0:
        lemma4(S, stats)
    if h == 3:                                            # section 5
        if S.sigma == 0:
            assert 2 * (ha + hb) >= S.f2
        else:
            assert 2 * (S.eQ + 2 * (S.sigma - 1) + ua + ub - 2) >= S.f2
        stats["base"] += 1
        return
    b = sum(v // k == 0 and v + k in S.sites or v // k == h - 1 and v - k in S.sites for v in S.outer)
    assert b >= 2 * S.sigma + S.mu0
    assert 2 * k * b >= 2 * (2 * S.m - S.f2)              # b >= (2/k)(m-f)
    n2 = Counter(S.rows)
    if any(S.rows[i] == 0 and S.tau((1, S.L[i][1])) in S.at for i in range(S.n)):    # contact
        assert all(n2[j] >= 2 for j in range(1, h - 1)) and S.H1 >= 1 and S.sigma >= 1
        G = (k - 2) * (S.eQ + 2 * (S.sigma - 1) + ua + ub - 2) + 2 * (S.H1 - 1)
        assert 2 * G >= (k - 2) * S.f2
        assert (k - 2) * (S.w - D) >= w0 * G              # section 4
        stats["contact"] += 1
        return
    moved = False
    for name, N, t in chord_moves(S):
        assert len(N.sites) < len(S.sites) and N.w <= S.w - t * w0 and N.f2 >= S.f2 - 2 * t
        stats["move " + name + (" f>0" if S.f2 > 0 else "")] += 1
        moved = True
    if moved:
        return
    N, image = push(S, adj2)
    wt2, _ = weights(h - 2, k)
    # w(pi K) = w(K) + u((2/k) m - b), with u = wt[k]/k^(s-1) and k^(s-1) = k * k^(s-2)
    assert k * sum(wt2[v] for v in image) * k == k * S.w + wt[k] * (2 * S.m - k * b)
    assert N.f2 >= S.f2
    stats["push"] += 1
    stats["push f>0"] += S.f2 > 0


def sample(h, k, tries, seed):
    adj, _, _ = ep2.mobius(h, k)
    wt, D = weights(h, k)
    assert 2 * k * wt[0] + 2 * sum(wt[k:-k:k]) == D       # (W)
    adj2 = ep2.mobius(h - 2, k)[0] if h > 3 else None
    rng = random.Random(seed)
    stats, seen, K = Counter(), set(), None
    size = lambda K: sum(len(p) for p in K.values())
    for step in range(tries):
        if step % 200 == 0:
            K = column_member(h, k, rng.choice((0, 0, rng.randrange(h // 2))), *sorted(rng.sample(range(k), 2)))
            bias = rng.choice((0, 1, 1, 2))
            deep = step % 400 == 200                      # half of the walks look for large f
            f2 = 0
        else:
            N = reroute(K, adj, rng, h * k)
            if N is None or (size(N) > size(K) and rng.random() < bias * (size(N) - size(K)) / k):
                continue
            if deep:
                new = Sub(N, h, k, adj).f2
                if new < f2 and rng.random() < 0.9:
                    continue
                f2 = new
            K = N
        key = frozenset(frozenset(e) for p in K.values() for e in zip(p, p[1:]))
        if key not in seen:
            seen.add(key)
            test(K, h, k, adj, adj2, stats)
    return f"M({h},{k}): {len(seen)} sampled: " + ", ".join(f"{a} {b}" for a, b in sorted(stats.items()))


def exact(h, k):
    adj, _, _ = ep2.mobius(h, k)
    weight, D = weights(h, k)
    limit, faces, pairs, bound = fraccover3.verify_cover(adj, weight, D)
    assert bound == D
    return f"L({h},{k}) exact: light odd cycles={faces}, pairs={pairs}, least bound={bound} = D"


def run(job):
    t0 = time.time()
    out = job[0](*job[1:])
    print(f"{job[0].__name__}{job[1:]} took {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return out


if __name__ == "__main__":
    jobs = [(sample, h, k, 10000, 1000 * h + k) for h, k in SAMPLES]
    jobs += [(exact, h, k) for h, k in EXACT]
    with get_context("fork").Pool(min(4, os.cpu_count() or 1)) as pool:
        for line in pool.imap(run, jobs, chunksize=1):
            print(line, flush=True)
    print("ALL CHECKS PASSED")
