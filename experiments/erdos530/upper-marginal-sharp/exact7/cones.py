"""Enumerate generic maximum-weight rules by cutting rational polyhedral cones.

The public entry point is antihole/enum_fast.py --cones. A ray stores primitive
integer coordinates, all their subset sums, and its active-inequality bitmask.
"""
import json
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd
from operator import itemgetter
from time import monotonic

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def subset_sums(coords):
    values = [0]
    for c in coords:
        values += [s + c for s in values]
    return values


@cache
def ray_sums(coords):
    return subset_sums(coords)


def bisect_cone(rays, values, tag, dimension):
    """Keep one copy of each old ray on each side and cut all crossing two-faces."""
    pos = []
    neg = []
    zero = []
    for ray, val in zip(rays, values):
        x, sums, tight = ray
        if val > 0:
            pos.append((ray, val))
        elif val < 0:
            neg.append((ray, val))
        else:
            zero.append((x, sums, tight | tag))
    for (p, _, tp), vp in pos:
        for (q, _, tq), vq in neg:
            common = tp & tq
            if common.bit_count() < dimension - 2:
                continue
            if any(x != p and x != q and tight & common == common for x, _, tight in rays):
                continue
            # This is the unique ray of the two-face lying on the cutting plane.
            t = Fraction(vp, vp - vq)
            u, d = t.as_integer_ratio()
            coords = tuple((d - u) * a + u * b for a, b in zip(p, q))
            divisor = gcd(*coords)
            coords = tuple(a // divisor for a in coords)
            zero.append((coords, ray_sums(coords), common | tag))
    assert zero
    return [r for r, _ in pos] + zero, [r for r, _ in neg] + zero


def orthant(n):
    rays = []
    for i in range(n):
        coords = tuple(int(j == i) for j in range(n))
        tight = sum(1 << (1 << j) for j in range(n) if j != i)
        rays.append((coords, ray_sums(coords), tight))
    return rays


def generic_point(rays, n):
    # The interior sum has integral gaps. A binary tie-break below a single
    # scaled unit makes *all* subset weights distinct and preserves those gaps.
    interior = [sum(coords[i] for coords, _, _ in rays) for i in range(n)]
    assert min(interior) > 0
    return tuple((a << n) + (1 << i) for i, a in enumerate(interior))


def rule_witness(adj, rule):
    """A positive integral weight vector strictly realizing this given rule."""
    n = len(adj)
    rays = orthant(n)
    for x in range(1, 1 << n):
        v = (x & -x).bit_length() - 1
        bit = 1 << v
        left = rule[x ^ bit]
        right = bit | rule[x & ~(bit | adj[v])]
        assert rule[x] in (left, right)
        chosen, other = (left, right) if rule[x] == left else (right, left)
        values = [sums[chosen] - sums[other] for _, sums, _ in rays]
        assert max(values) > 0
        if min(values) < 0:
            rays, _ = bisect_cone(rays, values, 1 << x, n)
    a = generic_point(rays, n)
    weight = subset_sums(a)
    for x in range(1 << n):
        candidates = [s for s in range(1 << n) if s & ~x == 0 and
                      all(not (s >> i & 1 and adj[i] & s) for i in range(n))]
        assert rule[x] in candidates
        assert all(weight[rule[x]] > weight[s] for s in candidates if s != rule[x])
    return a


def enumerate_rules(name, graph_data, output):
    start = monotonic()
    n, adj, indep, _, syms = graph_data
    assert 1 <= n <= 7
    size = 1 << n
    independent = set(indep)
    f = bytearray(size)
    # In a dependent X, omitting v and taking v exhaust the independent sets.
    # Choose a non-isolated v. A disconnected X splits into two proper submasks.
    pivot = {}
    component = {}
    for x in range(1, size):
        if x in independent:
            continue
        v = max((i for i in range(n) if x >> i & 1), key=lambda i: (adj[i] & x).bit_count())
        bit = 1 << v
        pivot[x] = (x ^ bit, bit, x & ~(bit | adj[v]))
        part = frontier = bit
        while frontier:
            i = (frontier & -frontier).bit_length() - 1
            frontier ^= 1 << i
            fresh = adj[i] & x & ~part
            part |= fresh
            frontier |= fresh
        if part != x:
            component[x] = part, x ^ part

    maps = []
    for p in syms:
        indices = subset_sums(tuple(1 << i for i in p))
        table = bytes(indices + list(range(size, 256)))
        inv = sorted(range(size), key=indices.__getitem__)
        maps.append((table, itemgetter(*inv)))

    representatives = set()
    seen = set()
    stats = Counter()
    def record(rays):
        rule = bytes(f)
        stats["leaves"] += 1
        if rule in seen:
            return
        # The sum of all rays is an interior point. Recheck a witness for every
        # orbit by the independent take/omit recurrence, including every mask.
        weight = subset_sums(generic_point(rays, n))
        assert len(set(weight)) == size
        for x in range(size):
            if x in independent:
                assert f[x] == x
            else:
                omit, bit, rest = pivot[x]
                left, right = f[omit], bit | f[rest]
                assert weight[left] != weight[right]
                assert f[x] == (left if weight[left] > weight[right] else right)
        orbit = {bytes(reorder(rule.translate(table))) for table, reorder in maps}
        assert rule in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        representatives.add(min(orbit))

    def visit(x, rays):
        while x < size:
            if x in independent:
                f[x] = x
            elif x in component:
                s, t = component[x]
                f[x] = f[s] | f[t]
            else:
                omit, bit, rest = pivot[x]
                left, right = f[omit], bit | f[rest]
                union = left | right
                if union < x:
                    # The winner on X belongs to this smaller union.
                    f[x] = f[union]
                    assert f[x] == left or f[x] == right
                else:
                    values = [sums[left] - sums[right] for _, sums, _ in rays]
                    lo, hi = min(values), max(values)
                    assert lo or hi, "distinct forms on a full-dimensional cone"
                    if lo < 0 < hi:
                        positive, negative = bisect_cone(rays, values, 1 << x, n)
                        stats["cuts"] += 1
                        f[x] = left
                        visit(x + 1, positive)
                        f[x] = right
                        rays = negative
                    else:
                        f[x] = left if hi > 0 else right
            x += 1
        record(rays)

    rays = orthant(n)
    visit(0, rays)
    assert len(seen) == stats["leaves"] == stats["cuts"] + 1
    with open(output, "w") as out:
        json.dump([list(f) for f in sorted(representatives)], out)
    print(f"{name} rules={len(seen)} classes={len(representatives)} symmetries={len(syms)} "
          f"cone_cuts={stats['cuts']} seconds={monotonic() - start:.2f}", flush=True)
