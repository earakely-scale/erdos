"""EP3C (Erdos #530, BOUND P9c, task t-4043da80f3): EP3's certificate w.x > alpha_w on every triangle-free odd-K4
subdivision with all six path lengths <= LMAX, by parity type (all-odd / star / C4).  See EP3C.md.

For every length vector (l_01, l_02, l_03, l_12, l_13, l_23) in [1, LMAX]^6 whose four faces are odd and of length >= 5
(triangle-free; odd faces force length >= 5 once >= 4):
  * the parity type is read off the even paths (EP3 section 1); the C4 type with BOTH matching paths of length 1 is
    the one exception: there neither matching pair is stable, so EP3 section 1's B does not exist (asserted: both
    matching paths have length 1, and ep3.certify returns None); other stable Z may exist, e.g. the midpoints of ab, cd
    for lengths (2,2,1,1,2,2), but certify finds no certificate (there w.x = alpha_w = 12);
  * Z1 = EP3 section 1's heavy set: B = {} / {a} / {a, d} by type (for C4 the matching path ad is a long one, length
    >= 3), filled by ep3.heavy_set; Z2 = the heavy set inside ep3.certify's returned certificate;
  * for each of Z1, Z2 the script asserts: Z stable, all four face rows tight, and the hypothesis of EP3C's Lemma:
    every one of the six paths has exactly ONE light edge (both ends outside Z);
  * it builds w = sum of the rows tight at x exactly as ep3.certify does, computes alpha_w with cover.alpha_dp and
    asserts w.x > alpha_w, and records the gap w.x - alpha_w;
  * for n <= BRUTE_MAX it re-checks alpha_w by brute force over all stable sets (independent of cover.alpha_dp).

Stdlib plus scipy (only because ep3 imports ep, which imports scipy).  Deterministic.
Timings go to stderr only.  Refuses to run without assertions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import ep3                                         # noqa: E402  (abstract, faces, heavy_set, certify, parity_type)
import cover                                       # noqa: E402  (alpha_dp)

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
BRUTE_MAX = 16
KEYS = sorted(combinations(range(4), 2))          # (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)


def section1_B(Q):
    """EP3 section 1's branch part: None for the C4 exception."""
    ev = [key for key in KEYS if (len(Q[key]) - 1) % 2 == 0]
    if not ev:
        return ()
    if len(ev) == 3:                               # star: the common vertex of the three even paths
        (a,) = set.intersection(*(set(k) for k in ev))
        return (a,)
    odd = [key for key in KEYS if key not in ev]   # C4: the two odd paths form a perfect matching
    assert len(odd) == 2 and not set(odd[0]) & set(odd[1])
    longs = [key for key in odd if len(Q[key]) - 1 >= 3]
    return tuple(longs[0]) if longs else None


def weight(adj, Q, Z):
    n = len(adj)
    F = ep3.faces(Q)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]
    assert not any(u in Z and v in Z for u, v in edges)                   # Z stable
    assert all(2 * len(Z & set(C)) == len(C) - 3 for C in F)              # every face row tight at x
    for key in KEYS:                                                       # Lemma hypothesis: one light edge per path
        p = Q[key]
        assert sum(1 for u, v in zip(p, p[1:]) if u not in Z and v not in Z) == 1, (key, p, sorted(Z))
    x = [Fraction(2, 3) if v in Z else Fraction(1, 3) for v in range(n)]
    w = [0] * n
    for u, v in edges:
        if x[u] + x[v] == 1:
            w[u] += 1
            w[v] += 1
    for C in F:
        for v in C:
            w[v] += 1
    val = sum(wi * xi for wi, xi in zip(w, x))
    assert val.denominator == 1
    return w, int(val)


def brute_alpha(adj, w):
    n = len(adj)
    best = 0
    def rec(i, banned, s):
        nonlocal best
        if i == n:
            best = max(best, s)
            return
        rec(i + 1, banned, s)
        if not banned >> i & 1:
            rec(i + 1, banned | adj[i], s + w[i])
    rec(0, 0, 0)
    return best


def main():
    t0 = time.time()
    print(f"EP3C: w.x > alpha_w on every triangle-free odd-K4 subdivision with all path lengths <= {LMAX}")
    print("path order: " + " ".join(f"{i}{j}" for i, j in KEYS))
    count = Counter()
    gaps = Counter()
    brute = 0
    exceptions = []
    for lens in product(range(1, LMAX + 1), repeat=6):
        L = dict(zip(KEYS, lens))
        Fl = [L[(i, j)] + L[(j, k)] + L[(i, k)] for i, j, k in ep3.TRIPLES]
        if any(f % 2 == 0 or f < 5 for f in Fl):
            continue
        adj, Q = ep3.abstract(lens)
        typ = ep3.parity_type(Q)
        B = section1_B(Q)
        if B is None:                              # C4, both matching paths of length 1
            assert typ == "C4"
            odd = [key for key in KEYS if (len(Q[key]) - 1) % 2 == 1]
            assert all(len(Q[key]) == 2 for key in odd)
            assert ep3.certify(adj, Q) is None
            exceptions.append(lens)
            count[(typ, "exception")] += 1
            continue
        assert not any(adj[u] >> v & 1 for u, v in combinations(B, 2))
        Z1 = ep3.heavy_set(adj, Q, B)
        w1, v1 = weight(adj, Q, Z1)
        a1 = cover.alpha_dp(adj, [Q[key] for key in KEYS], w1)
        assert v1 > a1, (lens, typ, B)
        cert = ep3.certify(adj, Q)
        assert cert is not None
        Z2 = {v for v, xv in enumerate(cert[1]) if xv == Fraction(2, 3)}
        w2, v2 = weight(adj, Q, Z2)
        assert w2 == cert[2] and v2 == cert[3]
        a2 = cover.alpha_dp(adj, [Q[key] for key in KEYS], w2)
        assert a2 == cert[4] and v2 > a2
        if len(adj) <= BRUTE_MAX:
            assert brute_alpha(adj, w1) == a1 and brute_alpha(adj, w2) == a2
            brute += 1
        count[(typ, "certified")] += 1
        gaps[(typ, v1 - a1, v2 - a2, tuple(B) == tuple(cert[0]))] += 1
    print()
    print("type      certified  exception")
    for typ in ("all-odd", "star", "C4"):
        print(f"{typ:8s}  {count[(typ, 'certified')]:9d}  {count[(typ, 'exception')]:9d}")
    total = sum(v for (t, k), v in count.items() if k == "certified")
    print(f"total certified {total}; exceptions {len(exceptions)} (C4 with both matching paths of length 1)")
    print(f"alpha_w re-checked by brute force on {brute} cases with n <= {BRUTE_MAX}")
    print()
    print("gap w.x - alpha_w (section-1 Z, certify's Z, same B?): count")
    for key in sorted(gaps):
        print(f"  {key[0]:8s} {key[1]} {key[2]} {str(key[3]):5s}: {gaps[key]}")
    assert all(g1 == 1 and g2 == 1 for (_, g1, g2, _) in gaps)
    print("asserted: every gap is exactly 1; every Z has exactly one light edge per path")
    print(f"[time {time.time() - t0:.1f} s]", file=sys.stderr)


if __name__ == "__main__":
    main()
