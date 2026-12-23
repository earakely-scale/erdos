"""REACHDENSE4 (P9s, route 2): re-lifting repair of affine Ruzsa images at smaller primes, active k=3 row.

For a prime p with n = p(p-1) < M, a residue r in [1, n] (0 -> n) has the lifts r and r + n when r + n <= M ("double"),
and only r otherwise ("single").  Choosing one lift per residue keeps the set Sidon (REACHDENSE2 Lemma 2), so the only
conflicts are those that involve the marks.  A conflict y + s = s1 + s2 (y an extra mark, s, s1, s2 image elements) whose
three elements are all single and which holds as integers is FORCED: no choice of lifts breaks it, and one of its
elements must be deleted.  The same holds for 2y = s + s1 with s, s1 single.  A family of pairwise disjoint forced
conflicts is a lower bound on the deletions of ANY lift-or-delete repair of that image.  If it exceeds the slack
(p - 1) + #extra - ceil(4m/5), no such repair reaches density 4/5 with all eight marks.

Run: python3 -IB reachdense4.py   (imports reachmob, ruzsa_marks, ruzsa_repair unchanged)
"""
import sys
from collections import Counter
from itertools import combinations

import numpy as np

sys.path.insert(0, ".")
import reachmob  # noqa: E402
from ruzsa_marks import is_prime, primitive_root, power_table  # noqa: E402
from ruzsa_repair import Image  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")

RATIOS = (0.805, 0.82, 0.85, 0.88, 0.9, 0.95, 1.0)  # p = largest prime <= ratio * m


def best_line(p, a, marks, n):
    g = primitive_root(p)
    G = power_table(g, p)
    H = [int(G[(a * (y % (p - 1))) % (p - 1)]) for y in marks]
    best = None
    for i, j in combinations(range(8), 2):
        if marks[i] >= n or marks[j] >= n:
            continue
        dy, dH = (marks[j] - marks[i]) % p, (H[j] - H[i]) % p
        if dH == 0:
            continue
        lam = dy * pow(dH, -1, p) % p
        d = (marks[i] - lam * H[i]) % p
        inside = [k for k in range(8) if marks[k] < n and (lam * H[k] + d - marks[k]) % p == 0]
        if best is None or len(inside) > len(best[2]):
            best = (lam, d, inside)
    return best


def packing(conflicts):
    used, k = set(), 0
    for c in sorted(conflicts, key=lambda c: (len(c), c)):
        if not used.intersection(c):
            used.update(c)
            k += 1
    return k


def analyse(p, a, marks, m, M, need):
    n = p * (p - 1)
    assert n <= M
    lam, d, inside = best_line(p, a, marks, n)
    A = Image(p, a, lam, d)
    res = np.where(A.res == 0, n, A.res)  # residue in [1, n]
    assert len(set(res.tolist())) == p - 1
    single = res + n > M
    for k in inside:  # an in-image mark is the lift of its own residue; it must keep that (single-valued) lift
        assert marks[k] < n and bool(A.member([marks[k]])[0])
    in_vals = {marks[k] for k in inside}
    extra = [y for k, y in enumerate(marks) if k not in inside]
    order = np.argsort(res)
    sres = res[order]

    def lookup_single(t):
        t = np.asarray(t, dtype=np.int64)
        i = np.minimum(np.searchsorted(sres, t), len(sres) - 1)
        j = order[i]
        return np.where((sres[i] == t) & single[j], j, -1)

    E = np.arange(p - 1, dtype=np.int64)
    forced_all, per_mark, tdist = [], {}, Counter()
    for y in extra:
        conf = []
        e, e2 = A.diff_solve(y - res)  # y + res[e] == res[i] + res[e2]  (mod n), i = element s1
        ok = (e >= 0) & (e != E)  # e == i means y = res[e2] mod n (a residue collision), not a 3-term conflict
        ee, ee2 = np.maximum(e, 0), np.maximum(e2, 0)
        t = y + res[ee] - res - res[ee2]
        assert np.all(t[ok] % n == 0)
        tdist.update((t[ok] // n).tolist())
        f = ok & (t == 0) & single & single[ee] & single[ee2]
        for i in np.flatnonzero(f):
            conf.append(tuple(sorted({int(i), int(e[i]), int(e2[i])})))
        j = lookup_single(2 * y - res)  # 2y = s + s1, both single
        for i in np.flatnonzero((j >= 0) & single):
            conf.append(tuple(sorted({int(i), int(j[i])})))
        conf = sorted(set(conf))
        per_mark[y] = (len(conf), packing(conf))
        forced_all += conf
    forced_all = sorted(set(forced_all))
    pk = packing(forced_all)
    slack = p - 1 + len(extra) - need
    dbl = int((~single).sum())
    print(f"p={p} (p/m={p / m:.4f}) n/M={n / M:.4f} h=g^{a}: marks in image {sorted(in_vals)}, extra {len(extra)}; "
          f"double-lift elements {dbl} ({dbl / (p - 1):.4f}); slack {slack}")
    print(f"   t=(y+s-s1-s2)/n distribution over the mod-n conflicts: {dict(sorted(tdist.items()))}")
    print(f"   forced conflicts per extra mark (count, disjoint): {[per_mark[y] for y in extra]}")
    print(f"   all extra marks: forced {len(forced_all)}, disjoint lower bound {pk} vs slack {slack}: "
          f"{'NO lift-or-delete repair of this image' if pk > slack else 'not excluded by forced conflicts'}")
    return pk, slack, per_mark


def constraints(A, res, n, y):
    """All conflicts y + s = s1 + s2 and 2y = s + s1 of a lifted image, as rows (v0, v1, v2; coefficients; t0).

    With lifts res + eps*n the conflict holds iff sum_j coef_j * eps[v_j] == t0.  Columns with v = -1 are unused."""
    p1 = len(res)
    E = np.arange(p1, dtype=np.int64)
    e, e2 = A.diff_solve(y - res)
    ok = (e >= 0) & (e != E)
    ee, ee2 = np.maximum(e, 0), np.maximum(e2, 0)
    t = (y + res[ee] - res - res[ee2])[ok]
    assert np.all(t % n == 0)
    V = np.stack([E[ok], ee2[ok], ee[ok]], axis=1)  # s1, s2, s
    K = np.tile(np.array([1, 1, -1], dtype=np.int64), (len(V), 1))
    T = t // n
    order = np.argsort(res)
    sres = res[order]
    r = (2 * y - res) % n
    r = np.where(r == 0, n, r)
    i = np.minimum(np.searchsorted(sres, r), p1 - 1)
    j = order[i]
    okp = (sres[i] == r) & (j > E)  # each unordered pair once; j == E would mean y = s mod n
    tp = 2 * y - res[okp] - res[j[okp]]
    assert np.all(tp % n == 0)
    Vp = np.stack([E[okp], j[okp], np.full(int(okp.sum()), -1)], axis=1)
    Kp = np.tile(np.array([1, 1, 0], dtype=np.int64), (len(Vp), 1))
    return np.concatenate([V, Vp]), np.concatenate([K, Kp]), np.concatenate([T, tp // n])


def level2(p, a, marks, m, M, need, pair, extra_idx, hold=()):
    """Lower bound on deletions of any lift-or-delete repair of the image through marks[pair] that adds marks[extra_idx].

    Level 1: conflicts with no double-lift element that hold (forced).  Level 2: a double element k for which one
    single-only conflict blocks eps_k = 0 and another blocks eps_k = 1; a repair deletes k or an element of the two
    conflicts, so the union (<= 5 elements) must be hit.  The bound is a greedy packing of pairwise disjoint sets."""
    n = p * (p - 1)
    g = primitive_root(p)
    G = power_table(g, p)
    H = [int(G[(a * (y % (p - 1))) % (p - 1)]) for y in marks]
    i, j = pair
    lam = (marks[j] - marks[i]) * pow(H[j] - H[i], -1, p) % p
    d = (marks[i] - lam * H[i]) % p
    A = Image(p, a, lam, d)
    res = np.where(A.res == 0, n, A.res)
    dbl = res + n <= M
    inside = [k for k in range(8) if marks[k] < n and (lam * H[k] + d - marks[k]) % p == 0]
    assert set(pair) <= set(inside) and set(hold) <= set(inside) and not set(extra_idx) & set(inside)
    sets = []
    for k in extra_idx:
        V, K, T = constraints(A, res, n, marks[k])
        Vc = np.maximum(V, 0)
        D = dbl[Vc] & (V >= 0)
        nd = D.sum(axis=1)
        f = (nd == 0) & (T == 0)
        sets += [tuple(sorted(set(int(v) for v in row if v >= 0))) for row in V[f]]
        one = np.flatnonzero(nd == 1)
        col = np.argmax(D[one], axis=1)
        kk = V[one, col]
        c = (K[one] * (V[one] == kk[:, None])).sum(axis=1)  # total coefficient of the double element
        val = np.where(c != 0, T[one] // np.where(c == 0, 1, c), -9)
        good = (c != 0) & (val * c == T[one]) & ((val == 0) | (val == 1))
        blocked = {}
        for r, k2, v in zip(one[good].tolist(), kk[good].tolist(), val[good].tolist()):
            blocked.setdefault((k2, v), r)
        for (k2, v), r0 in blocked.items():
            if v == 0 and (k2, 1) in blocked:
                r1 = blocked[(k2, 1)]
                sets.append(tuple(sorted({int(x) for x in V[r0] if x >= 0} | {int(x) for x in V[r1] if x >= 0})))
    sets = sorted(set(sets))
    pk = packing(sets)
    slack = p - 1 + len(extra_idx) - need
    return len(sets), pk, slack


def main():
    C, I, X, _, ell, L = reachmob.make_row(3, True)
    m, M = ell**4, ell**8
    need = -(-4 * m // 5)
    marks = sorted(I)
    print(f"== active row k=3, M={M}, m={m}, ceil(4m/5)={need}, marks {marks}")
    rows = []
    for r in RATIOS:
        p = int(r * m)
        while not is_prime(p):
            p -= 1
        pk, slack, per_mark = analyse(p, 1, marks, m, M, need)
        rows.append((p, pk, slack, min(v[1] for v in per_mark.values())))
    print("summary (p, disjoint forced, slack, cheapest single extra mark):")
    for row in rows:
        print("  ", row)
    print("level-2 bound, image through the two largest marks (h = g), extra marks by index into the sorted marks:")
    for r in RATIOS:
        p = int(r * m)
        while not is_prime(p):
            p -= 1
        for ex in ((0, 1), (0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 3, 4), (0, 1, 2, 3, 4, 5)):
            ns, pk, slack = level2(p, 1, marks, m, M, need, (6, 7), ex)
            print(f"   p={p} extra {ex}: {ns} sets, disjoint {pk} vs slack {slack}: "
                  f"{'excluded' if pk > slack else 'not excluded'}", flush=True)
    print("level-2 bound, three-mark images (found by scanning h = g^a in increasing a), extra marks 0 and 1:")
    for p, a, tri in ((374719, 44471, (3, 5, 6)), (374719, 89323, (4, 6, 7)), (388403, 13261, (5, 6, 7))):
        assert is_prime(p)
        ns, pk, slack = level2(p, a, marks, m, M, need, tri[1:], (0, 1), hold=tri)
        print(f"   p={p} h=g^{a} image holds marks {tri}: {ns} sets, disjoint {pk} vs slack {slack}: "
              f"{'excluded' if pk > slack else 'not excluded'}", flush=True)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
