"""Stage 2: put an affine Ruzsa image A (holding 3 marks) in [1,M], add the other marks, delete conflicts.

A = {x mod n : x mod p == lam*h^(x mod (p-1)) + d}, n = p(p-1); each residue lifted to itself (0 -> n).
Run: python3 -B ruzsa_repair.py <row.json> <p> <a> [extra]   (h = g^a, g the least primitive root; a from stage 1)
"""
import json
import sys
from collections import Counter
from itertools import combinations

import numpy as np

from ruzsa_marks import primitive_root, power_table, is_prime

if not __debug__:
    raise RuntimeError("run with assertions enabled")


class Image:
    def __init__(self, p, a, lam, d):
        self.p, self.n = p, p * (p - 1)
        g = primitive_root(p)
        self.G = power_table(g, p)  # G[k] = g^k
        self.L = np.empty(p, dtype=np.int64)
        self.L[self.G] = np.arange(p - 1)  # L[g^k] = k
        self.a, self.ainv = a, pow(a, -1, p - 1)
        self.lam, self.d = lam, d
        e = np.arange(p - 1, dtype=np.int64)
        self.res = self.crt(e, self.curve(e))  # residue of the element with exponent e
        self.lift = np.where(self.res == 0, self.n, self.res)

    def hpow(self, e):
        return self.G[(self.a * (e % (self.p - 1))) % (self.p - 1)]

    def curve(self, e):
        return (self.lam * self.hpow(e) + self.d) % self.p

    def crt(self, e, t):
        p = self.p
        return e + (p - 1) * ((e - t) % p)

    def member(self, x):
        x = np.asarray(x, dtype=np.int64) % self.n
        return (x % self.p) == self.curve(x % (self.p - 1))

    def diff_solve(self, delta):
        """For residues delta, the exponents (e, e2) with res[e2] - res[e] == delta mod n, or -1 if none (Sidon: unique)."""
        p = self.p
        delta = np.asarray(delta, dtype=np.int64) % self.n
        d1, d2 = delta % (p - 1), delta % p
        ok = (d1 != 0) & (d2 != 0)
        hd = self.hpow(d1)
        den = self.lam * ((hd - 1) % p) % p  # nonzero when d1 != 0 since h is primitive
        den = np.where(ok, den, 1)
        inv = self.G[(-self.L[den]) % (p - 1)]
        w = d2 * inv % p  # = h^e
        w = np.where(ok, w, 1)
        e = (self.L[w] * self.ainv) % (p - 1)
        return np.where(ok, e, -1), np.where(ok, (e + d1) % (p - 1), -1)


def repair(row, p, a, extra=None):
    assert is_prime(p)
    ell = row["ell"]
    m, M = ell**4, ell**8
    marks, X = row["I"], set(row["X"])
    need = -(-4 * m // 5)
    n = p * (p - 1)
    assert n <= M
    g = primitive_root(p)
    G = power_table(g, p)
    H = [int(G[(a * (y % (p - 1))) % (p - 1)]) for y in marks]
    best = None
    for i, j in combinations(range(8), 2):
        dy, dH = (marks[j] - marks[i]) % p, (H[j] - H[i]) % p
        if dH == 0:
            continue
        lam = dy * pow(dH, -1, p) % p
        d = (marks[i] - lam * H[i]) % p
        inside = [k for k in range(8) if (lam * H[k] + d - marks[k]) % p == 0]
        if best is None or len(inside) > len(best[2]):
            best = (lam, d, inside)
    lam, d, inside = best
    A = Image(p, a, lam, d)
    print(f"p={p} n={n} M={M} h=g^{a} lam={lam} d={d}: marks in the image {[marks[k] for k in inside]}")
    # The in-image marks are lifted to themselves (each mark < n, so it already is its own residue).
    assert all(marks[k] < n for k in inside)
    assert len(set(A.res.tolist())) == p - 1
    lift = A.lift.copy()
    pos = {int(r): e for e, r in enumerate(A.res)}
    protected = set()
    for k in inside:
        e = pos[marks[k] % n]
        assert lift[e] == marks[k]
        protected.add(e)
    out = [marks[k] for k in range(8) if k not in inside]
    extra = len(out) if extra is None else extra
    dropped = out[extra:]  # marks left out of this sub-run (reported, not added)
    out = out[:extra]
    marks = [y for y in marks if y not in dropped]
    print(f"extra marks added: {out}; marks not added in this sub-run: {dropped}")
    order = np.argsort(lift)
    sorted_lift = lift[order]

    def lookup(t):
        """exponent index of the element with integer value t, or -1."""
        t = np.asarray(t, dtype=np.int64)
        i = np.searchsorted(sorted_lift, t)
        i = np.minimum(i, len(sorted_lift) - 1)
        return np.where(sorted_lift[i] == t, order[i], -1)

    conflicts = []  # tuples of exponent indices; one of them must go
    E = np.arange(p - 1, dtype=np.int64)
    per_mark = Counter()
    for y in out:
        # y + s = s1 + s2 with s1 = s' ranging over A (difference form y - s1 = s2 - s).
        e, e2 = A.diff_solve(y - lift)
        ok = e >= 0
        s, s2 = np.where(ok, lift[np.maximum(e, 0)], 0), np.where(ok, lift[np.maximum(e2, 0)], 0)
        hit = ok & (y + s == lift + s2)
        for i in np.flatnonzero(hit):
            conflicts.append(tuple(sorted({int(i), int(e[i]), int(e2[i])})))
        per_mark[y] += int(hit.sum())
        # 2y = s + s'
        j = lookup(2 * y - lift)
        for i in np.flatnonzero(j >= 0):
            conflicts.append(tuple(sorted({int(i), int(j[i])})))
        per_mark[y] += int((j >= 0).sum())
    for y, z in combinations(out, 2):
        for t in (y + z - lift, lift + y - z, lift + z - y):  # y+z = s+s', y-z = s'-s, z-y = s'-s
            j = lookup(t)
            for i in np.flatnonzero(j >= 0):
                conflicts.append(tuple(sorted({int(i), int(j[i])})))
    for y in out:
        for z in out:
            for w in out:
                if len({y, z, w}) == 3 or (y == z != w):
                    for t in (y + z - w,):
                        j = lookup([t])
                        if j[0] >= 0:
                            conflicts.append((int(j[0]),))
            if y != z:
                if (y + z) % 2 == 0:  # y + z = 2s
                    j = lookup([(y + z) // 2])
                    if j[0] >= 0:
                        conflicts.append((int(j[0]),))
                j = lookup([2 * y - z])  # 2y = z + s
                if j[0] >= 0:
                    conflicts.append((int(j[0]),))
    conflicts = sorted(set(conflicts))
    freq = Counter(i for c in conflicts for i in c)
    removed = {int(i) for i in np.flatnonzero(np.isin(lift, list(X)))}
    for c in sorted(conflicts, key=len):
        if any(i in removed for i in c):
            continue
        cand = [i for i in c if i not in protected]
        assert cand, f"conflict among marks only: {c}"
        removed.add(max(cand, key=lambda i: freq[i]))
    # Lower bound on ANY deletion repairing these conflicts (core-site removals aside): pairwise disjoint conflicts.
    used, packing = set(), 0
    for c in sorted(conflicts, key=len):
        if not used.intersection(c):
            used.update(c)
            packing += 1
    slack = p - 1 + len(out) - need
    print(f"disjoint conflicts (lower bound on deletions from this image) {packing}; slack |A|+extra-ceil(4m/5) = {slack}; "
          f"deletion-only repair of this lifted image cannot reach ceil(4m/5): {packing > slack}; "
          f"elements with a second lift in [1,M]: {int((lift + n <= M).sum())}")
    keep = [int(lift[i]) for i in range(p - 1) if i not in removed]
    I = sorted(keep + out)
    print(f"one-extra-mark conflicts per extra mark: {dict(per_mark)}")
    print(f"distinct conflicts {len(conflicts)}, removed {len(removed)} (core-site hits "
          f"{int(np.isin(lift, list(X)).sum())}); |I| = {len(I)} vs ceil(4m/5) = {need}; "
          f"density |I|/m = {len(I) / m:.4f}; meets (H1) size: {len(I) >= need}")
    assert set(marks) <= set(I) and len(set(I)) == len(I) and not (X & set(I)) and max(I) <= M and min(I) >= 1
    return I


def main():
    row = json.load(open(sys.argv[1]))
    extra = int(sys.argv[4]) if len(sys.argv) > 4 else None
    repair(row, int(sys.argv[2]), int(sys.argv[3]), extra)


if __name__ == "__main__":
    main()
