"""Projection (residue-count) test for near-perfect cyclic Sidon sets.

Theorem 2 of NOTES.md: if D exists with missing pair +-d, then for every
divisor w of n the counts c_i = |{a in D : a = i mod w}| are nonnegative
integers with sum k and, for every s mod w,
    sum_i c_i c_{i+s} = lam_s,
    lam_s = [s=0] k + n/w - [s=0] - #{e in {d,-d} : e = s mod w}.
This script searches all such vectors exhaustively (up to rotation, taking
c_0 maximal) and reports whether any exists.

Usage: python3 project.py k g w   (or import feasible()).
"""
import sys


def targets(k, g, w):
    n = k * (k - 1) + 3
    lam = [n // w] * w
    lam[0] += k - 1
    for e in (g % n, (-g) % n):
        lam[e % w] -= 1
    return lam


class Budget(Exception):
    pass


def feasible(k, g, w, want_all=False, budget=None):
    lam = targets(k, g, w)
    if min(lam) < 0:
        return []
    sols = []
    c = [0] * w
    # partial autocorrelation over assigned pairs (i, j), both < pos
    acc = [0] * w
    nodes = [0]

    def rec(pos, remaining, sq):
        nodes[0] += 1
        if budget is not None and nodes[0] > budget:
            raise Budget
        if pos == w:
            if remaining == 0 and acc == lam:
                sols.append(tuple(c))
                return not want_all
            return False
        r = w - pos
        hi = min(remaining, c[0]) if pos > 0 else remaining
        lo = 0
        for x in range(hi, lo - 1, -1):
            # squares bound: rest must have sum remaining-x over r-1 slots
            rest = remaining - x
            nsq = sq + x * x
            if nsq > lam[0]:
                continue
            if r - 1 == 0:
                if rest != 0:
                    continue
            else:
                if nsq + (rest * rest + r - 2) // (r - 1) > lam[0]:
                    continue
                if pos > 0 and rest > (r - 1) * c[0]:
                    break
            c[pos] = x
            ok = True
            changed = []
            if x:
                for j in range(pos):
                    if c[j]:
                        s1 = (pos - j) % w
                        s2 = (j - pos) % w
                        v = x * c[j]
                        acc[s1] += v
                        changed.append((s1, v))
                        if s2 != s1:
                            acc[s2] += v
                            changed.append((s2, v))
                        else:
                            pass
                acc[0] += x * x
                changed.append((0, x * x))
                for s, _ in changed:
                    if acc[s] > lam[s]:
                        ok = False
                        break
            if ok and rec(pos + 1, rest, nsq):
                for s, v in changed:
                    acc[s] -= v
                c[pos] = 0
                return True
            for s, v in changed:
                acc[s] -= v
            c[pos] = 0
        return False

    rec(0, k, 0)
    return sols


if __name__ == "__main__":
    k, g, w = map(int, sys.argv[1:4])
    print(targets(k, g, w), feasible(k, g, w))
