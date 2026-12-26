"""P9cj (Erdős #530): put-backs into LK39's 18-site sets that are not h-perfect.

Each witness gives integer weights w and a point x = y/3 on an induced subgraph through the
put-back site v. x satisfies every edge, clique and odd-cycle row, and w.x > alpha_w, all in
exact integer arithmetic. All 18 put-backs of both covers are refuted. No solver, no search. Run python3 -IB mobterm_lk45.py here.
"""
import resource
import sys
import time
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))

import mobterm_lk17 as lk17
import mobterm_lk24 as lk24
import mobterm_lk36 as lk36
import mobterm_lk39 as lk39

# (cover, v): (alpha_w, {site: (w, 3x)})
WIT = {
    ("S138", 17853): (4, {16516: (1, 1), 16707: (1, 2), 16898: (1, 1), 17089: (1, 2), 17280: (1, 1), 17471: (1, 2), 17662: (1, 1), 17853: (1, 1), 18044: (1, 1), 18235: (1, 1)}),
    ("S138", 18426): (5, {16325: (1, 2), 16516: (1, 1), 16707: (1, 1), 16898: (1, 1), 17089: (2, 2), 17280: (1, 1), 17471: (1, 2), 17662: (1, 1), 18044: (1, 1), 18426: (1, 1), 18808: (1, 1)}),
    ("S138", 18617): (5, {16516: (1, 2), 16707: (1, 1), 16898: (1, 1), 17089: (1, 1), 17280: (2, 2), 17471: (1, 1), 17662: (1, 1), 18044: (1, 2), 18235: (1, 1), 18617: (1, 1), 18999: (1, 1)}),
    ("S138", 19190): (3, {17089: (1, 2), 17280: (1, 1), 17471: (1, 1), 17662: (1, 2), 18808: (1, 1), 18999: (1, 1), 19190: (1, 1), 19381: (1, 1)}),
    ("S138", 19954): (3, {19763: (1, 1), 19954: (1, 1), 20145: (1, 1), 20336: (1, 1), 21482: (1, 2), 21673: (1, 1), 21864: (1, 1), 22055: (1, 2)}),
    ("S138", 20527): (5, {20145: (1, 1), 20527: (1, 1), 20909: (1, 1), 21100: (1, 2), 21482: (1, 1), 21673: (1, 1), 21864: (2, 2), 22055: (1, 1), 22246: (1, 1), 22437: (1, 1), 22628: (1, 2)}),
    ("S138", 20718): (5, {20336: (1, 1), 20718: (1, 1), 21100: (1, 1), 21482: (1, 1), 21673: (1, 2), 21864: (1, 1), 22055: (2, 2), 22246: (1, 1), 22437: (1, 1), 22628: (1, 1), 22819: (1, 2)}),
    ("S138", 21291): (4, {20909: (1, 1), 21100: (1, 1), 21291: (1, 1), 21482: (1, 1), 21673: (1, 1), 21864: (1, 2), 22055: (1, 1), 22246: (1, 2), 22437: (1, 1), 22628: (1, 2)}),
    ("S138P", 17853): (4, {16516: (1, 2), 16707: (1, 1), 16898: (1, 2), 17089: (1, 1), 17280: (1, 2), 17471: (1, 1), 17662: (1, 1), 17853: (1, 1), 18044: (1, 1), 18235: (1, 1)}),
    ("S138P", 18426): (5, {16325: (1, 2), 16516: (1, 1), 16707: (1, 1), 16898: (1, 1), 17089: (2, 2), 17280: (1, 1), 17471: (1, 1), 17662: (1, 2), 18044: (1, 1), 18426: (1, 1), 18808: (1, 1)}),
    ("S138P", 18617): (5, {16516: (1, 2), 16707: (1, 1), 16898: (1, 1), 17089: (1, 1), 17280: (2, 2), 17471: (1, 1), 17662: (1, 2), 18044: (1, 1), 18235: (1, 1), 18617: (1, 1), 18999: (1, 1)}),
    ("S138P", 19190): (3, {17089: (1, 2), 17280: (1, 1), 17471: (1, 1), 17662: (1, 2), 18808: (1, 1), 18999: (1, 1), 19190: (1, 1), 19381: (1, 1)}),
    ("S138P", 19954): (4, {19954: (1, 1), 20336: (1, 2), 21482: (1, 1), 21673: (1, 1), 21864: (1, 1), 22055: (1, 1), 23201: (1, 2), 23392: (1, 1), 23583: (1, 1), 23774: (1, 2)}),
    ("S138P", 20527): (6, {20145: (1, 2), 20527: (1, 1), 21100: (1, 1), 21482: (1, 1), 21864: (1, 1), 22246: (1, 1), 22437: (1, 2), 22628: (1, 1), 22819: (1, 2), 23201: (1, 2), 23392: (1, 1), 23583: (1, 1), 23774: (1, 2), 23965: (1, 1)}),
    ("S138P", 20718): (6, {20336: (1, 1), 20718: (1, 1), 21100: (1, 1), 21482: (1, 1), 22055: (2, 2), 22246: (1, 1), 22437: (1, 1), 22628: (1, 1), 22819: (1, 2), 23201: (1, 2), 23392: (1, 1), 23583: (1, 2), 23774: (1, 1)}),
    ("S138P", 21291): (5, {20909: (1, 1), 21100: (1, 1), 21291: (1, 1), 21482: (1, 1), 22437: (1, 1), 22628: (1, 2), 23201: (1, 1), 23392: (1, 2), 23583: (1, 1), 23774: (1, 2), 23965: (1, 1), 24156: (1, 2)}),
}

# Long witnesses (found by cc-amber-ibis, thread of t-6a4be746f8): induced K4 subdivisions.
# "v|branch:3x;...|path/..." with six paths given by waypoints; decode() rebuilds the sites, x and w.
LONG = {
    "S138": """
12705|19008:1;23192:2;24684:1;24738:2|19008,22064,21682,18053,-14406,23192/19008,18835,-16165,-22961,24684/19008,22446,24738/23192,24520,-26421,-21246,17889,-21322,-23028,-24738,24738/23192,-28149,24684/24684,-15032,-10995,-26041,24738
14424|17289:1;21473:2;24711:1;24756:1|17289,18626,18244,21473/17289,16934,-12736,-25989,-22987,24711/17289,22446,-26461,24756/21473,20500,-16089,-23065,-21327,-23037,24756/21473,24711/24711,-28140,-15225,-25086,-24765,24756
16134|16507:1;24684:2;24693:2;24765:1|16507,14410,15943,-12718,-24079,24684/16507,18799,19181,16689,-12669,-25776,-23046,24765/16507,19945,21855,22619,22810,21473,24693/24684,24693/24684,-16374,22935,21273,20309,-17817,20940,24756,24765/24693,-28122,-13506,-25086,26475,24765
19372|16507:1;24684:1;24693:1;24702:1|16507,-12678,18781,24684/16507,22046,22810,24702/16507,19945,17653,22210,24693/24684,24693/24684,14459,-19608,-21318,28198,-13035,22139,-28135,-26425,-28153,-24710,24702/24693,24702
19572|24684:1;24693:1;24702:1;26403:1|24684,24693/24684,-16183,-19599,21318,23028,22255,21873,18244,10986,-14406,18035,19945,20327,17271,20709,22810,24702/24684,26403/24693,-19540,21264,-19558,-17866,-11008,-12736,-26180,26403/24693,-26416,24702/24702,28158,26403
19772|17844:2;22619:2;23001:1;23192:1|17844,19745,20509,19363,21082,-22974,16178,-17880,-21300,21491,17098,22255,21873,18244,-12718,-25798,-24688,-22996,23001/17844,22619/17844,19563,23192/22619,22237,20136,12696,10968,-27641,-26425,23192/22619,23001/23001,23192
23010|12714:1;14451:1;16152:2;16170:1|12714,-14446,14451/12714,-24322,19608,-19714,21264,22992,-26412,-15420,-17889,16170/12714,16152/14451,-11017,-28082,-24715,-24751,19790,17880,21109,20727,18626,20345,19963,16152/14451,16170/16152,16170
24729|16507:1;24684:1;24693:1;24702:1|16507,13478,13878,11004,-28060,24693/16507,22428,24702/16507,19945,22210,24684/24684,24693/24684,-16183,-16170,18053,21682,22446,26466,24702/24693,24702
26448|17289:1;24684:2;24693:2;24702:2|17289,-14437,-24647,24684/17289,16925,-22950,24702/17289,22446,24756,-28158,24693/24684,24693/24684,-14655,-11004,-12714,-12669,-10941,-12651,-26528,23046,16471,17435,20500,24711,24702/24693,24702
28176|10995:1;11004:1;24738:1;26493:1|10995,11004/10995,-12687,-10959,12669,-19545,18017,-14379,-10932,28564,26484,26493/10995,18053,19963,21873,22637,24738/11004,-28065,24738/11004,-14446,-12736,26388,21264,17898,-18948,-23675,26493/24738,-28189,-24760,26493
""",
    "S138P": """
10968|24684:2;24693:2;24738:2;24756:1|24684,24693/24684,14451,-16152,20154,22064,22828,24738/24684,14082,-11013,-25850,-26484,-28194,24756/24693,26421,28131,-26443,-24733,24738/24693,-22965,21250,-19526,-24765,24756/24738,-26461,-24751,24756
12687|17080:1;17289:1;23019:2;24702:2|17080,21682,22064,17289/17080,19745,20318,19172,20891,20500,-17817,-19234,-16161,20554,23019/17080,20518,21473,-24702,24702/17289,16916,-10999,-14455,22955,24702/17289,22446,23019/23019,26448,28176,-18663,-22169,-24697,24702
14415|14988:1;15561:1;17662:1;19381:1|14988,-26412,-22965,-18281,-14442,-12714,-14424,17480,20727,22828,23201,21100,19381/14988,15561/14988,18235,17662/15561,17662/15561,19381/17662,19381
16134|16507:1;24684:1;24693:1;24702:1|16507,10977,28040,24693/16507,18608,18990,18408,20127,20891,-22974,24684/16507,19945,21855,22619,-24702,24702/24684,24693/24684,-16183,-12723,16152,18835,-21331,-18192,-19531,12669,-25776,-28194,24702/24693,24702
19572|12678:1;14397:1;16116:1;23055:2|12678,-25012,23055/12678,-10950,28539,23756,16689,16116/12678,14397/14397,18417,20709,21282,22819,-26452,-24760,-23050,23055/14397,16116/16116,23122,23055
19754|16507:1;16525:2;24702:1;24738:2|16507,23070,-26466,24738/16507,22237,-24702,24702/16507,19945,17653,-21329,21118,18635,20354,19972,17480,22637,22255,16525/16525,-14428,-16165,-19612,22983,24693,24702/16525,21491,24738/24702,-26443,-24733,24738
19772|16507:1;16525:1;24693:1;24702:1|16507,-14379,-10932,-28589,-26412,24693/16507,18608,18990,16853,-26540,-23019,22255,22064,16525/16507,23192,-24702,24702/16525,17116,23165,24693/16525,19963,17671,20163,20736,19399,21118,20554,22601,24702/24693,24702
23010|16507:1;24684:2;24702:1;26457:1|16507,-10950,28539,-26466,26457/16507,17271,19745,20127,19172,20891,-24702,24702/16507,19945,22046,22428,21282,-17866,-11017,-26180,24693,24684/24684,-16183,-19608,24756,26448,26457/24684,-22969,24702/24702,26839,26457
24720|18244:1;24702:1;24747:1;24756:1|18244,10977,28045,-22978,24702/18244,18817,18635,20736,24747/18244,21682,22446,23001,-14397,-10950,-28539,24756/24702,21273,18679,20554,24756/24702,-28153,24747/24747,24756
26430|14433:2;17871:1;21318:2;21500:1|14433,17889,20554,21318/14433,10986,-12727,-25225,-28126,-24751,-23027,21500/14433,17871/17871,20536,22064,-22965,17898,20873,-22987,-17835,-12660,26528,-21318,21318/17871,21500/21318,21500
""",
}

BAD = 10**9
SMALL = {(c, v) for c, v in WIT if v not in (17853, 21291)}    # put-backs whose one uncertified piece has 39 sites


def min_odd_walk(a, y):
    """Least sum of (3 - y_u - y_v) over closed walks of odd length (dense DP over all lengths)."""
    V, INF, best = sorted(a), 10**9, 10**9
    for s in V:
        d = {(u, p): INF for u in V for p in (0, 1)}
        d[s, 0] = 0
        for _ in range(2 * len(V)):          # Bellman-Ford; the lengths are >= 0
            for u in V:
                for p in (0, 1):
                    for t in a[u]:
                        d[t, 1 - p] = min(d[t, 1 - p], d[u, p] + 3 - y[u] - y[t])
        best = min(best, d[s, 1])
    return best


def alpha(a, w):
    """Maximum weight of a stable set, over all subsets of the vertex set."""
    V = sorted(a)
    ix = {v: i for i, v in enumerate(V)}
    nb = [sum(1 << ix[u] for u in a[v]) for v in V]
    val, best = [0] * (1 << len(V)), 0       # -1 marks a set that is not stable
    for m in range(1, 1 << len(V)):
        i = m.bit_length() - 1
        r = m ^ (1 << i)
        val[m] = -1 if val[r] < 0 or nb[i] & r else val[r] + w[V[i]]
        best = max(best, val[m])
    return best


def check(name, v, X, nb, T):
    al, W = WIT[name, v]
    Q = set(W)
    assert v in T and Q <= X and Q & T == {v}   # an induced subgraph of H' - (T - v) through v
    a = {u: nb[u] & Q for u in Q}
    w, y = {u: c for u, (c, _) in W.items()}, {u: c for u, (_, c) in W.items()}
    assert all(c > 0 for c in w.values()) and all(0 <= c <= 3 for c in y.values())
    assert all(u not in a[u] and all(u in a[t] for t in a[u]) for u in Q)
    assert all(y[u] + y[t] <= 3 for u in Q for t in a[u])
    assert not any(all(t in a[u] for u, t in combinations(K, 2)) for K in combinations(sorted(Q), 4))
    odd = min_odd_walk(a, y)
    assert odd >= 3                             # odd cycles, triangles included
    got, wy = alpha(a, w), sum(w[u] * y[u] for u in Q)
    assert got == al and wy > 3 * al
    where = ""
    if (name, v) in SMALL:
        P = [P for P in lk36.atoms_through(v) if lk24.certify(P) is None]
        assert len(P) == 1
        VP = {u for e in P[0] for u in e}
        assert len(VP) == 39 and Q <= VP
        where = f"; inside P_{v} ({len(VP)} sites, {len(P[0])} edges)"
    m = sum(map(len, a.values())) // 2
    print(f"  v = {v}: {len(Q)} sites, {m} edges, w.x = {wy}/3 > alpha_w = {al}{where}")


def bfs_path(a, s, t):
    """The breadth-first path from s to t (neighbours in increasing order, first parent kept)."""
    par, queue = {s: None}, deque([s])
    while t not in par:
        u = queue.popleft()
        for z in sorted(a[u]):
            if z not in par:
                par[z] = u
                queue.append(z)
    p = [t]
    while par[p[-1]] is not None:
        p.append(par[p[-1]])
    return p[::-1]


def decode(line, a):
    """v, branch sites, the six paths, y = 3x and w from one line of LONG; a = adjacency of H' - (T - v)."""
    v, br, ps = line.split("|")
    top = {int(k): int(c) for k, c in (b.split(":") for b in br.split(";"))}
    y, w, paths = dict(top), Counter(), {}
    for s in ps.split("/"):
        way = [int(z) for z in s.split(",")]
        p = way[:1]
        for s0, t0 in zip(way, way[1:]):
            p += bfs_path(a, s0, t0)[1:]
        m = len(p) - 1
        L = [top[p[0]] if i % 2 == 0 else 3 - top[p[0]] for i in range(m + 1)]
        R = [top[p[m]] if (m - i) % 2 == 0 else 3 - top[p[m]] for i in range(m + 1)]
        t = min(i for i in range(m) if L[i] == R[i + 1] == 1)
        for i in range(1, m):
            y[p[i]] = L[i] if i <= t else R[i]
            w[p[i]] += 2                         # an inner path site lies on two faces
        for i in range(m):
            if i != t:
                w[p[i]] += 1
                w[p[i + 1]] += 1
        paths[frozenset((p[0], p[m]))] = p
    for b in top:
        w[b] += 3                                # a branch site lies on three faces
    return int(v), sorted(top), paths, y, dict(w)


def alpha_subdivision(top, paths, w):
    """Maximum weight of a stable set of a K4 subdivision: all branch choices, then a DP on each path."""
    best = 0
    for bits in product((0, 1), repeat=4):
        on = dict(zip(top, bits))
        tot = sum(w[b] for b in top if on[b])
        for p in paths.values():
            out, take = (-BAD, 0) if on[p[0]] else (0, -BAD)
            for u in p[1:-1]:
                out, take = max(out, take), out + w[u]
            tot += out if on[p[-1]] else max(out, take)
        best = max(best, tot)
    return best


def check_long(line, X, nb, T):
    """One induced K4 subdivision: every edge and cycle row, alpha_w and the gap, in integers."""
    v0 = int(line.split("|")[0])
    H = X - (T - {v0})
    v, top, paths, y, w = decode(line, {u: nb[u] & H for u in H})
    assert v == v0 and len(top) == 4
    assert set(paths) == {frozenset(e) for e in combinations(top, 2)}
    Q, inner = set(top), [u for p in paths.values() for u in p[1:-1]]
    assert len(inner) == len(set(inner)) and not Q & set(inner)
    Q |= set(inner)
    assert Q <= X and Q & T == {v} and set(y) == set(w) == Q
    E = {frozenset(e) for p in paths.values() for e in zip(p, p[1:])}
    assert E == {frozenset((u, z)) for u in Q for z in nb[u] & Q}      # induced, so exactly this subdivision
    assert len(E) > 6                                                 # not K4 itself, so no K4
    assert all(c > 0 for c in w.values()) and set(y.values()) <= {1, 2}
    assert all(sum(y[u] for u in e) <= 3 for e in E)
    size = {k: len(p) - 1 for k, p in paths.items()}
    slack = {k: sum(3 - y[u] - y[z] for u, z in zip(p, p[1:])) for k, p in paths.items()}
    cycles = [[frozenset(e) for e in combinations(f, 2)] for f in combinations(top, 3)]
    a, *rest = top
    cycles += [[k for k in paths if k not in (frozenset((a, b)), frozenset(set(rest) - {b}))] for b in rest]
    assert len(cycles) == 7                                           # all cycles of a K4 subdivision
    odd = [c for c in cycles if sum(size[k] for k in c) % 2]
    assert odd == cycles[:4] and all(sum(slack[k] for k in c) >= 3 for c in odd)
    al, wy = alpha_subdivision(top, paths, w), sum(w[u] * y[u] for u in Q)
    assert wy > 3 * al
    print(f"  v = {v}: K4 subdivision, {len(Q)} sites, {len(E)} edges, w.x = {wy}/3 > alpha_w = {al}")
    return v


def controls():
    """C5 at x = 1/3 passes and at x = 2/3 on one vertex fails; K4 at 1/3 is a gap over alpha = 1."""
    c5 = {i: {(i + 1) % 5, (i - 1) % 5} for i in range(5)}
    assert min_odd_walk(c5, dict.fromkeys(c5, 1)) == 5 and alpha(c5, dict.fromkeys(c5, 1)) == 2
    assert min_odd_walk(c5, {0: 2, 1: 1, 2: 2, 3: 1, 4: 1}) == 1      # 7/3 > 2: rejected
    k4 = {i: set(range(4)) - {i} for i in range(4)}
    assert min_odd_walk(k4, dict.fromkeys(k4, 1)) == 3 and alpha(k4, dict.fromkeys(k4, 1)) == 1
    tri = {frozenset(e): list(e) for e in combinations(range(4), 2)}
    tri[frozenset((0, 1))] = [0, 4, 5, 1]                             # an edge of K4 replaced by a path
    adj = {u: set() for u in range(6)}
    for p in tri.values():
        for u, z in zip(p, p[1:]):
            adj[u].add(z)
            adj[z].add(u)
    for w in ({u: 1 for u in adj}, {u: 1 + u * u % 5 for u in adj}):
        assert alpha_subdivision([0, 1, 2, 3], tri, w) == alpha(adj, w)
    print("controls passed")


def main():
    start = time.monotonic()
    controls()
    _, X, E = lk17.base()
    X = set(X)
    for name, fn, sha in lk17.COVERS:
        _, nb = lk17.host(fn, sha, X, E)
        T = set(lk39.CERT[name][0])
        lk36.T = T
        lk36.G.update(U=X, nb=nb)
        vs = [v for c, v in sorted(WIT) if c == name]
        print(f"== {name}")
        for v in vs:
            check(name, v, X, nb, T)
        big = [check_long(line, X, nb, T) for line in LONG[name].split()]
        assert len(big) == 10 and sorted(vs + big) == sorted(T)
        print(f"  all {len(T)} put-backs refuted: {len(vs)} small and {len(big)} long witnesses")
    print("ALL CHECKS PASSED")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{time.monotonic() - start:.2f} s, peak RSS {rss} KiB", file=sys.stderr)


if __name__ == "__main__":
    main()
