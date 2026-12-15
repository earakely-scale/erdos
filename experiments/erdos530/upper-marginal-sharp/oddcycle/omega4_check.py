"""Check the three-vertex reduction and the odd-cycle bounds in OMEGA4.md."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O, since the checker uses assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import omega_check
import omega4_window as window
from omega4_window import submasks
import split_check as sc


@lru_cache(None)
def patterns(n):
    """Full-support patterns, shortened lengths, and longest one-copy runs."""
    full = (1 << n) - 1
    result = []
    for d in range(full + 1):
        o = full ^ d
        if not o:
            result.append((d, o, 1, 0))  # a single common independent set
            continue
        start = (o & -o).bit_length() - 1
        length = o.bit_count()
        run = 0
        for j in range(1, n + 1):
            if d >> ((start + j) % n) & 1:
                run += 1
            elif run:
                length += 1 if run % 2 else 2
                run = 0
        assert run == 0 and length % 2 == 1 and length <= n
        run = longest = 0
        for i in range(2 * n):
            run = run + 1 if o >> (i % n) & 1 else 0
            longest = max(longest, min(run, n))
        result.append((d, o, length, longest))
    return result


@lru_cache(None)
def exterior_masks(n, y):
    # Short cycle in cyclic order w, q, ..., p. The mask index here omits w.
    path = tuple((y + 2 + j) % n for j in range(n - 3))
    lift = [0]
    for v in path:
        lift += [m | (1 << v) for m in lift]
    return path, lift


def check_triple(weights, f, h, y, stats):
    n = len(weights)
    x, z = (y - 1) % n, (y + 1) % n
    path, lift = exterior_masks(n, y)
    p, q = path[-1], path[0]
    bx, by, bz = 1 << x, 1 << y, 1 << z
    triple = bx | by | bz
    u, v, w = weights[x], weights[y], weights[z]
    c = max(v, u) + max(v, w) - v
    dp, dq = v - max(v, u), v - max(v, w)
    t = max(v, u + w) - c
    assert t >= 0 and (t == 0) == (v > u + w)

    # Directly optimize over the five independent sets for each boundary state.
    local_sets = [(0, 0), (u, bx), (v, by), (w, bz), (u + w, bx | bz)]
    opt = {}
    for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
        allowed = [(cost, m) for cost, m in local_sets
                   if not (i and m & bx) and not (j and m & bz)]
        best, local = max(allowed)
        assert sum(cost == best for cost, _ in allowed) == 1
        assert best == c + dp * i + dq * j + t * (i == j == 0)
        opt[i, j] = local

    old_h = []
    for outside in lift:
        Y = triple | outside
        I = f[Y]
        assert I & triple == opt[(I >> p) & 1, (I >> q) & 1]
        old_h.append(h[Y])

    ap = [t] + [weights[i] for i in path]
    ap[-1] += dp
    ap[1] += dq
    missed = 0
    if not t:
        missed = bx | bz
        assert all(mask & by for mask in old_h)
        stats["dominant"] += 1
    elif ap[-1] <= 0 or ap[1] <= 0:
        missed = ((1 << p) if ap[-1] <= 0 else 0) | ((1 << q) if ap[1] <= 0 else 0)
        stats["nonpositive"] += 1
    else:
        # Preserve every strict comparison of the integer scores, including all
        # optima with w present. Break any ties on subsets from which w is absent.
        scale = 1 << (n - 2)
        generic = [scale * weight + (1 << i) for i, weight in enumerate(ap)]
        fp = sc.rule_from_weights(n - 2, generic)
        hp = sc.h_of(n - 2, fp)
        new_h = [hp[1 | (a << 1)] for a in range(len(lift))]
        for a, outside in enumerate(lift):
            Y = triple | outside
            I, J = f[Y], fp[1 | (a << 1)]
            assert I & ~triple == lift[J >> 1]
            assert bool(J & 1) == (I & ((1 << p) | (1 << q)) == 0)
            assert old_h[a] & ~triple == lift[new_h[a] >> 1]
        stats["shortened"] += 1

    full = len(lift) - 1
    for d in range(full + 1):
        o = full ^ d
        old_total = new_total = 0
        for s in submasks(o):
            a, b = d | s, d | (o ^ s)
            K = old_h[a] & old_h[b]
            old_total += K.bit_count()
            if missed:
                assert (old_h[a] | old_h[b]) & missed == 0
            else:
                Kp = new_h[a] & new_h[b]
                assert K & ~triple == lift[Kp >> 1]
                assert (K & triple).bit_count() <= 1 + (Kp & 1)
                new_total += Kp.bit_count()
        count = 1 << o.bit_count()
        if missed:
            assert old_total <= (n // 2) * count
        else:
            assert old_total <= count + new_total
    stats["triple_splits"] += 3 ** (n - 3)


def direct_sums(h, d, o):
    return sum((h[d | s] & h[d | (o ^ s)]).bit_count() for s in submasks(o))


def check_group(label, n, rules):
    stats = Counter()
    worst = Fraction(0)
    for weights, f in rules:
        h = sc.h_of(n, f)
        full = (1 << n) - 1
        dominant = [i for i in range(n) if weights[i] > weights[i-1] + weights[(i+1) % n]]
        if dominant:
            for y in dominant:
                neighbors = (1 << ((y-1) % n)) | (1 << ((y+1) % n))
                assert all(h[Y] & (1 << y) and (not Y & (1 << y) or not h[Y] & neighbors)
                           for Y in range(full + 1))
        else:
            m = window.model(n)
            word = window.orientation(weights)
            peaks = ((word << 1) | (word >> (n - 1))) & ~word & full
            possible, forced = m.columns(word)
            actual_f = window.actual_columns(n, f)
            actual_h = window.actual_columns(n, h)
            assert all(not (col & ~ub) for col, ub in zip(actual_f, possible))
            assert all(not (col & ~ub) for col, ub in zip(actual_h, forced))
        for d, o, length, longest in patterns(n):
            count = 1 << o.bit_count()
            total = direct_sums(h, d, o)
            assert total <= (n // 2) * count, (weights, d, total, count)
            stats["patterns"] += 1
            stats["splits"] += count
            if not dominant and longest >= 4:
                valid, cap = m.split_columns(forced, d)
                _, actual = m.split_columns(actual_h, d)
                assert valid.bit_count() == count and sum(col.bit_count() for col in actual) == total
                assert all(not (col & ~ub) for col, ub in zip(actual, cap))
                hits, lower = m.upper_costs(d, valid, cap, actual)
                score = m.margin(count, hits, lower)
                # The margin is a lower bound on the actual rank slack.
                assert score <= (n // 2) * count - total or sum(lower) - count == score
                # The sum-of-edge-slacks test gives twice the rank slack.
                assert sum(lower) - count <= 2 * ((n // 2) * count - total)
                if n in (13, 15) and length == n and not (peaks & d):
                    assert score >= 0
                stats["bounds"] += 1
                if not (peaks & d):
                    assert sc.classify(n, weights, d, o) == "Omega"
                    stats["omega_four"] += 1
                    worst = max(worst, Fraction(total, count))
        for y in range(n):
            check_triple(weights, f, h, y, stats)
        stats["rules"] += 1
    print(f"{label}: {stats['rules']} rules, {stats['patterns']} full-support patterns, "
          f"{stats['splits']} splits; {stats['omega_four']} long-run Omega patterns, max mu {worst}")
    print(f"  triples: {stats['shortened']} shortened, {stats['dominant']} dominant middle, "
          f"{stats['nonpositive']} nonpositive boundary; {stats['triple_splits']} split checks")
    print(f"  optimizer envelopes, flip counts and interval bounds: {stats['bounds']} long-run "
          "patterns without a dominant vertex", flush=True)
    return stats


def classes(n):
    weights = json.loads((HERE / f"rules{n}_weights.json").read_text())
    saved = json.loads((HERE.parent / "cmax" / "logs" / f"rules{n}.json").read_text())
    assert len(weights) == len(saved) == {5: 12, 7: 148}[n]
    for a, f in zip(weights, saved):
        assert sc.rule_from_weights(n, a) == f
        yield a, f


def random_rules(n, count, seed):
    for i in range(count):
        _, a, f, _ = sc.draw_rule(n, i, seed)
        yield a, f


def eleven_example():
    a = (44, 34, 58, 35, 55, 50, 46, 51, 36, 59, 53)
    f = sc.rule_from_weights(11, a)
    stats, failures = omega_check.check_rule(11, a, f)
    assert stats["om"] > 0 and not failures
    h = sc.h_of(11, f)
    d = (1 << 0) | (1 << 3) | (1 << 8)
    o = (1 << 11) - 1 - d
    s = (1 << 4) | (1 << 5) | (1 << 9) | (1 << 10)
    flipped = s ^ ((1 << 5) | (1 << 6))
    K = h[d | s] & h[d | (o ^ s)]
    Kp = h[d | flipped] & h[d | (o ^ flipped)]
    assert K == sum(1 << v for v in (0, 2, 5, 6, 9))
    assert Kp == sum(1 << v for v in (0, 2, 4, 7, 9))
    assert sc.classify(11, a, d, o) == "Omega"
    assert Fraction(direct_sums(h, d, o), 1 << o.bit_count()) == Fraction(269, 64)
    print("C11 example from OMEGA section 4: original and flipped K reproduced, mu=269/64")
    return a, f


def nineteen_example():
    # A survivor of both shorter tests. Near-equal weights realise the edge
    # orientation, and distinct powers of two break every subset-sum tie.
    ranks = (17, 16, 12, 6, 0, 13, 7, 1, 8, 2, 9, 3, 14, 10, 4, 15, 11, 5, 18)
    weights = [(1 << 19) + (1 << r) for r in ranks]
    d = sum(1 << i for i in (1, 2, 4, 14, 16))
    o = ((1 << 19) - 1) ^ d
    assert sc.classify(19, weights, d, o) == "Omega"
    word = window.orientation(weights[:18], False)
    assert word == 19088 and d == 81942
    margins = []
    for trim in (2, 1, 0):
        size = 18 - 2 * trim
        mask = (d >> trim) & ((1 << size) - 1)
        signs = (word >> trim) & ((1 << (size - 1)) - 1)
        model = window.Window(size, False, mask)
        margins.append(model.certificate(signs, mask))
    assert margins[0] < 0 and margins[1] < 0 and margins[2] >= 0

    f = sc.rule_from_weights(19, weights)
    h = sc.h_of(19, f)
    possible, forced = model.columns(word)
    # Ascending submasks correspond to the reference model's compressed bits.
    availabilities = sorted(d | s for s in submasks(model.full ^ d))
    for exterior in (0, 1 << 18):
        for table, envelope in ((f, possible), (h, forced)):
            actual = window.actual_columns(18, [table[y | exterior] & model.full
                                                 for y in availabilities])
            assert all(not (col & ~ub) for col, ub in zip(actual, envelope))
    count = 1 << o.bit_count()
    mu = Fraction(direct_sums(h, d, o), count)
    assert mu <= 9
    print(f"C19 final-window example: 14/16/18 margin numerators {margins}; "
          f"both exterior availabilities and all {count} splits checked, mu={mu}")


def negative_control():
    failures = []
    for index, (a, f) in enumerate(classes(5)):
        h = sc.h_of(5, f)
        for d, o, _, longest in patterns(5):
            mu = Fraction(direct_sums(h, d, o), 1 << o.bit_count())
            if mu > 2:
                assert longest >= 4 and sc.classify(5, a, d, o) == "Omega"
                score = window.model(5).certificate(window.orientation(a), d)
                assert score < 0
                failures.append((index, d, mu))
                print(f"C5 base inequality fails: class {index}, D={d:05b}, mu={mu} > 2, "
                      f"certificate margin {score}/{1 << o.bit_count()}")
    expected = [(i, d, Fraction(17, 8)) for i, d in ((9, 0), (9, 16), (11, 0), (11, 4))]
    if failures != expected:
        raise ValueError(f"unexpected C5 failures: {failures}")
    print("EXPECTED FAILURE: all 12 classes checked, four violations of the proposed C5 base")
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random9", type=int, default=1000)
    parser.add_argument("--random11", type=int, default=100)
    parser.add_argument("--negative-control", action="store_true")
    args = parser.parse_args()
    if min(args.random9, args.random11) < 0:
        parser.error("sample counts must be nonnegative")
    if args.negative_control:
        return negative_control()
    check_group("C7 classes", 7, classes(7))
    check_group("C9 seed 9", 9, random_rules(9, args.random9, 9))
    check_group("C11 seed 11", 11, random_rules(11, args.random11, 11))
    check_group("C11 named example", 11, [eleven_example()])
    for n in (13, 15):
        long = [length for _, _, length, longest in patterns(n) if longest >= 4]
        print(f"C{n} labelled patterns with four consecutive ones: "
              f"{sum(length <= 11 for length in long)}/{len(long)} shorten to length at most 11")
        # The balanced draw (index 2) has no dominant vertex.
        _, a, f, _ = sc.draw_rule(n, 2, n)
        check_group(f"C{n} seed {n} index 2", n, [(a, f)])
    # Exterior decisions on a proper 14-vertex path, embedded in a larger cycle.
    n, length = 17, 14
    _, a, f, _ = sc.draw_rule(n, 2, n)
    h = sc.h_of(n, f)
    d, o = ((1 << n) - 1) ^ ((1 << length) - 1), (1 << length) - 1
    m = window.model(length, False)
    possible, forced = m.columns(window.orientation(a[:length], False))
    # All eight exterior availabilities, including the cases where the two ends
    # of the window belong to the same connected component.
    for ext in submasks(d):
        actual_f = window.actual_columns(length, [f[ext | s] & o for s in range(o + 1)])
        actual_h = window.actual_columns(length, [h[ext | s] & o for s in range(o + 1)])
        assert all(not (col & ~ub) for col, ub in zip(actual_f, possible))
        assert all(not (col & ~ub) for col, ub in zip(actual_h, forced))
    score = m.margin(1 << length, *m.upper_costs(0, *m.split_columns(forced, 0)))
    total = direct_sums(h, d, o)
    assert score >= 0 and total <= (n // 2) * (1 << length)
    print(f"C17 seed 17 index 2: all exterior availabilities agree with the 14-window bounds; "
          f"all {1 << length} splits at D={d}, mu={Fraction(total, 1 << length)}")
    nineteen_example()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
