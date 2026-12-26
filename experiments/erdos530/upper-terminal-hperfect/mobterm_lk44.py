"""MOBTERM_LK44 (Erdős #530, BOUND P9ci, t-659ec462ca): 18617 and 19763 cannot be put back on the L = 11 host.

T is LK33's 19-site set, H - T is h-perfect.  For eight sites t of T, WITNESS[t] = (alpha, {site: (w, 3x)}) is an
induced subgraph of H that meets T only in t, with a point x of its HSTAB and w.x > alpha_w.  So H - T' is not
h-perfect for any T' missing one of these t and contained in T.  Exact integers only; no solver, no search.
Run: python3 -IB mobterm_lk44.py > mobterm_lk44.log   (timing on stderr)
"""
import resource
import sys
import time
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7       # noqa: E402
import mobterm_lk11 as lk11     # noqa: E402
import mobterm_lk24 as lk24     # noqa: E402
import mobterm_lk30 as lk30     # noqa: E402
import mobterm_lk33 as lk33     # noqa: E402
import mobterm_lk36 as lk36     # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

WITNESS = {
    17853: (4, {16325: (1, 2), 16516: (1, 1), 16707: (1, 1), 16898: (1, 2), 17089: (1, 1), 17280: (1, 2),
            17471: (1, 1), 17662: (1, 1), 17853: (1, 1), 18044: (1, 1)}),
    18426: (5, {16516: (1, 2), 16707: (1, 1), 16898: (1, 1), 17089: (2, 2), 17280: (1, 1), 17471: (1, 1),
            17662: (1, 2), 18044: (1, 1), 18235: (1, 1), 18426: (1, 1), 18808: (1, 1)}),
    18617: (5, {16516: (1, 2), 16707: (1, 1), 16898: (1, 1), 17089: (1, 1), 17280: (2, 2), 17471: (1, 1),
            17662: (1, 1), 18044: (1, 2), 18235: (1, 1), 18617: (1, 1), 18999: (1, 1)}),
    19190: (3, {17089: (1, 2), 17280: (1, 1), 17471: (1, 1), 17662: (1, 2), 18808: (1, 1), 18999: (1, 1),
            19190: (1, 1), 19381: (1, 1)}),
    19763: (6, {19381: (1, 2), 19763: (1, 1), 20336: (1, 1), 20718: (1, 1), 21100: (1, 1), 21482: (1, 1),
            21673: (1, 2), 21864: (1, 1), 22055: (2, 2), 22246: (1, 1), 22437: (1, 1), 22628: (1, 2),
            22819: (1, 1)}),
    19954: (4, {18999: (1, 2), 19381: (1, 1), 19954: (1, 1), 20336: (1, 1), 20718: (1, 1), 21673: (1, 1),
            21864: (1, 2), 22055: (1, 1), 22246: (1, 2), 22437: (1, 1)}),
    20527: (3, {20527: (1, 1), 20718: (1, 1), 20909: (1, 1), 21100: (1, 1), 22246: (1, 2), 22437: (1, 1),
            22628: (1, 1), 22819: (1, 2)}),
    21291: (4, {20718: (1, 1), 20909: (1, 1), 21100: (1, 1), 21291: (1, 1), 21482: (1, 2), 21673: (1, 1),
            21864: (1, 2), 22055: (1, 1), 22246: (1, 2), 22437: (1, 1)}),
}


def odd_closed_walk(a, y):
    """Least length of an odd closed walk, edge uv having length 3 - y_u - y_v >= 0 (Bellman-Ford, double cover)."""
    best = None
    for s in a:
        d = {(s, 0): 0}
        for _ in range(2 * len(a)):
            for (u, p), q in list(d.items()):
                for v in a[u]:
                    t = q + 3 - y[u] - y[v]
                    if t < d.get((v, 1 - p), t + 1):
                        d[v, 1 - p] = t
        if (s, 1) in d and (best is None or d[s, 1] < best):
            best = d[s, 1]
    return best


def in_hstab(edges, y):
    """x = y/3 satisfies every row of HSTAB: checked on the enumerated rows, and again by shortest odd walks."""
    V, A = lk30.bitgraph(edges)
    rows = lk30.hstab_rows(len(V), A)
    first = all(v >= 0 for v in y.values()) and all(
        3 * r[0] + sum(c * y[v] for c, v in zip(r[1:], V)) >= 0 for r in rows)
    a = lk24.adj_of(edges)
    second = all(v >= 0 for v in y.values()) and all(y[u] + y[v] <= 3 for u, v in edges) \
        and odd_closed_walk(a, y) >= 3
    assert first == second                      # the witnesses have no K4, so both tests describe HSTAB
    return first, len(rows)


def alpha(a, w):
    """Maximum weight of a stable set (delete a vertex, or take it and delete its neighbours)."""
    def rec(S):
        if not S:
            return 0
        v = max(sorted(S), key=lambda u: len(a[u] & S))
        if not a[v] & S:
            return w[v] + rec(S - {v})
        return max(rec(S - {v}), w[v] + rec(S - {v} - a[v]))
    return rec(frozenset(a))


def alpha_enum(a, w):
    best = 0
    st = [(0, frozenset())]
    for v in sorted(a):
        st += [(q + w[v], S | {v}) for q, S in st if not a[v] & S]
    for q, _ in st:
        best = max(best, q)
    return best, len(st)


def check(t, T, X, nb):
    al, data = WITNESS[t]
    W = set(data)
    assert W <= X and W & T == {t}
    a = {u: nb[u] & W for u in W}
    edges = [(u, v) for u, v in combinations(sorted(W), 2) if v in a[u]]
    assert not any(all(v in a[u] for u, v in combinations(q, 2)) for q in combinations(sorted(W), 4))
    w, y = {v: p[0] for v, p in data.items()}, {v: p[1] for v, p in data.items()}
    assert all(p > 0 for p in w.values())
    ok, rows = in_hstab(edges, y)
    assert ok
    best, cnt = alpha_enum(a, w)
    assert best == al == alpha(a, w)
    val = sum(w[v] * y[v] for v in W)
    assert val > 3 * al
    print(f"  {t}: {len(W)} sites, {len(edges)} edges, {rows} clique and odd-cycle rows, {cnt} stable sets; "
          f"alpha_w = {al} < w.x = {val}/3")
    return W, edges, y


def main():
    t0 = time.time()
    _, _, _, _, _, X, E, S, nb = lk7.build()
    old = set(lk11.T_H)
    T = ((old - lk33.MOVES.keys()) | set(lk33.MOVES.values())) - lk33.APICES
    assert len(X) == 2473 and len(E) == 2583 and len(S) == 187 and len(T) == 19 and T <= X
    nb = {u: set(nb[u]) & X for u in X}
    print(f"LK7 H: {len(X)} sites, {len(E)} base edges, {len(S)} S edges; T = LK33's 19 sites")

    print("Witnesses (each meets T only in the site named first):")
    out = {t: check(t, T, X, nb) for t in sorted(WITNESS)}

    # controls: the test must reject a point outside HSTAB, and and tell 5-cycle points apart
    W, edges, y = out[18617]
    for v in sorted(W):
        z = dict(y)
        z[v] += 1
        assert not in_hstab(edges, z)[0]
    C5 = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    assert in_hstab(C5, {0: 3, 1: 0, 2: 3, 3: 0, 4: 0})[0] and not in_hstab(C5, {0: 1, 1: 2, 2: 1, 3: 2, 4: 1})[0]
    print("control: raising any one coordinate of x by 1/3 leaves HSTAB (witness 18617)")

    print("The pieces named in the task:")
    lk36.G.update(U=X, nb=nb)
    for back in ((18617, 19763), (18617,), (19763,)):
        lk36.T = T - set(back[1:])
        big = [P for P in lk36.atoms_through(back[0]) if lk24.certify(P) is None]
        assert len(big) == 1
        P = {v for e in big[0] for v in e}
        assert all(out[t][0] <= P for t in back)
        assert all(tuple(sorted(e)) in {tuple(sorted(f)) for f in big[0]} for t in back for e in out[t][1])
        print(f"  put back {list(back)}: {len(P)} vertices, {len(big[0])} edges; contains the witness of "
              f"{' and of '.join(map(str, back))}: NOT h-perfect")
    rest = sorted(T - WITNESS.keys())
    print(f"no witness given (open): {rest}")
    print(f"SUMMARY: if T' is a subset of T and H - T' is h-perfect, then T' contains {sorted(WITNESS)}")
    print(f"time {time.time() - t0:.0f} s, peak RSS {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB",
          file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
