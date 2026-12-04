#!/usr/bin/env python3
"""Brute-force test of the incidence lemma of upper-new-cover/NOTES.md, section 2, on small
random instances with planted translated and reflected copies of parts of the seed.

This is a sanity test of the combinatorial statement, not a proof.  It runs the procedure of
the proof literally (list, set aside, discard, bad comparisons) with a small threshold H0 and
asserts every intermediate claim and the conclusions, with the two Cauchy-Schwarz terms and
the list-size term replaced by their exact counts.  Written from the text of NOTES.md.
"""
import itertools
import random
import sys


def sidon_ok(S):
    sums = set()
    for a, b in itertools.combinations_with_replacement(sorted(S), 2):
        if a + b in sums:
            return False
        sums.add(a + b)
    return True


def random_sidon(rng, M, size):
    S, sums = [], set()
    for x in rng.sample(range(1, M + 1), M):
        new = {x + a for a in S} | {2 * x}
        if not (new & sums):
            S.append(x)
            sums |= new
            if len(S) == size:
                break
    return set(S)


def trial(rng, stats):
    M = rng.choice([60, 120, 300, 1000])
    S = random_sidon(rng, M, rng.randint(5, 14))
    assert sidon_ok(S)
    Sl = sorted(S)
    D = {a - b for a in S for b in S if a > b}
    # outsiders: planted translated / reflected copies of parts of the seed, plus noise
    B0 = set()
    for _ in range(rng.randint(1, 4)):
        part = rng.sample(Sl, rng.randint(2, len(Sl)))
        if rng.random() < 0.5:
            t = rng.randint(-M // 3, M // 3)
            B0 |= {a + t for a in part}
        else:
            t = rng.randint(2, 2 * M)
            B0 |= {t - a for a in part}
    B0 |= set(rng.sample(range(1, M + 1), rng.randint(0, 8)))
    B0 = {x for x in B0 if 1 <= x <= M and x not in S}
    if not B0:
        return
    U = S | B0
    # a graph on U in which S is independent
    mode = rng.choice(['empty', 'random', 'conflict'])
    E = set()
    quads_all = []
    for q4 in itertools.combinations(sorted(U), 4):
        a, b, c, d = q4
        if a + d == b + c or a + c == b + d or a + b == c + d:
            quads_all.append(q4)
    if mode == 'random':
        for p in itertools.combinations(sorted(U), 2):
            if not (p[0] in S and p[1] in S) and rng.random() < 0.15:
                E.add(p)
    elif mode == 'conflict':
        for q4 in quads_all:
            if rng.random() < 0.7:
                cand = [p for p in itertools.combinations(q4, 2) if not (p[0] in S and p[1] in S)]
                if cand:
                    E.add(rng.choice(cand))
    edge = lambda x, y: (min(x, y), max(x, y)) in E
    H0 = rng.choice([2, 2, 3, 4])
    # the list of isometries z -> sg*z + t
    rp, rm = {}, {}
    for x in B0:
        for a in S:
            rp[x + a] = rp.get(x + a, 0) + 1
            rm[x - a] = rm.get(x - a, 0) + 1
    # sum of squares bound of the proof
    b0, k = len(B0), len(S)
    assert sum(v * v for v in rp.values()) <= b0 * k + b0 * (b0 - 1)
    assert sum(v * v for v in rm.values()) <= b0 * k + b0 * (b0 - 1)
    listed = set()
    for t, v in rp.items():
        if v >= H0:
            listed.add((-1, t))
    for t, v in rm.items():
        if v >= H0:
            listed.add((1, t))
            listed.add((1, -t))
    app = lambda g, z: g[0] * z + g[1]
    inv = lambda g: (g[0], -g[1]) if g[0] == 1 else g
    assert all(inv(g) in listed for g in listed)
    aside = set()
    for g, g2 in itertools.combinations(sorted(listed), 2):
        common = {app(g, a) for a in S} & {app(g2, a) for a in S}
        assert len(common) <= 2
        aside |= common & B0
    assert len(aside) <= len(listed) * (len(listed) - 1)
    rest = sorted(B0 - aside)
    gx = {}
    for x in rest:
        maps = [g for g in listed if app(g, x) in S]
        assert len(maps) <= 1
        if maps:
            gx[x] = maps[0]
    B = set(x for x in rest if rng.random() < 0.9)
    b = len(B)
    if not B:
        return
    UB = S | B
    e = sum(1 for p in E if p[0] in UB and p[1] in UB)
    Q4 = sum(1 for q4 in quads_all if all(v in UB for v in q4)
             and not any(edge(p[0], p[1]) for p in itertools.combinations(q4, 2)))
    inc = [(x, a) for x in sorted(B) for a in Sl]
    discarded = set()
    for x, a in inc:
        if edge(x, a) or abs(x - a) in D:
            discarded.add((x, a))
    n1 = sum(1 for x, a in inc if (2 * a - x) in S)
    assert n1 * n1 <= 2 * k * k * b
    first = len(discarded)
    assert first <= e + n1 + 24 * Q4 + 6 * e
    live = [p for p in inc if p not in discarded]
    bad_first = set()
    n2 = 0
    for (x, a), (y, a2) in itertools.permutations(live, 2):
        if abs(x - a) != abs(y - a2):
            continue
        if x == y:
            bad = True
        elif a == a2:
            bad = True
            n2 += 1
        else:
            quad = (x, y, a, a2)
            edges = [p for p in itertools.combinations(quad, 2) if edge(p[0], p[1])]
            if not edges:
                bad = True
            elif edge(x, y):
                bad = True
            else:
                assert edge(x, a2) or edge(y, a)
                # the unique isometry taking x to a2 and a to y
                if x - a == y - a2:
                    g = (-1, x + a2)
                else:
                    assert x + y == a + a2
                    g = (1, a2 - x)
                assert app(g, x) == a2 and app(g, a) == y
                bad = g not in listed
                if not bad:
                    assert gx.get(x) == g
        if bad:
            bad_first.add((x, a))
    assert n2 * n2 <= b * b * (k + b)
    total = len(discarded | bad_first)
    bound = e + n1 + 24 * Q4 + 6 * e + 2 * b + n2 + 24 * Q4 + 6 * e + 4 * H0 * e
    assert total <= bound, (total, bound)
    surv = [p for p in live if p not in bad_first]
    by_dist = {}
    for x, a in surv:
        assert abs(x - a) not in D
        by_dist.setdefault(abs(x - a), []).append((x, a))
    repeated = 0
    partners = {}
    for d, lst in by_dist.items():
        assert len(lst) <= 2
        if len(lst) == 2:
            repeated += 1
            for (x, a), (y, a2) in (lst, lst[::-1]):
                g = gx[x]
                assert (app(g, a), app(g, x)) == (y, a2)
                assert y not in partners.setdefault(x, set())
                partners[x].add(y)
    stats['trials'] += 1
    stats['listed'] += bool(listed)
    stats['repeated'] += repeated
    stats['aside'] += len(aside)
    stats['max_ratio'] = max(stats['max_ratio'], total / bound if bound else 0)


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    rng = random.Random(530)
    stats = dict(trials=0, listed=0, repeated=0, aside=0, max_ratio=0.0)
    for _ in range(count):
        trial(rng, stats)
    print(f"incidence lemma: {stats['trials']} random instances, {stats['listed']} with a nonempty list, "
          f"{stats['aside']} vertices set aside, {stats['repeated']} surviving repeated distances, "
          f"largest discards/bound {stats['max_ratio']:.3f}; every assertion held")


if __name__ == '__main__':
    main()
