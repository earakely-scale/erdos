"""P9bq, outcome (c). Run python3 -IB mobterm_lk48.py. No optimizer is used."""
import resource
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
if not __debug__:
    raise RuntimeError("run with assertions enabled")

import numpy as np

import mobterm_lk15 as lk15
import mobterm_lk19 as lk19
import mobterm_lk22 as lk22
import mobterm_lk47 as lk47

CAP = 5
LIMIT = 1599
UNIT = 1000


def length(p):
    a, b = p
    return b - a


def pair(a, b):
    return (a, b) if a < b else (b, a)


def adjacency(X, edges):
    adj = {x: set() for x in X}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def by_length(X, G, lengths):
    return {(x, x + d) for d in lengths for x in X if x + d in X and x + d not in G[x]}


def by_sum(X, G, sums):
    return {(x, s - x) for s in sums for x in X
            if x < s - x and s - x in X and s - x not in G[x]}


def incident(p, vertices, X):
    """Pairs with the row sum or length meeting vertices. Deduplicate the two orientations."""
    s, d = sum(p), length(p)
    return {pair(x, y) for x in vertices for y in (s - x, x - d, x + d) if y in X and x != y}


def star_loads(X, rows, edges, sums, diffs):
    """Constant work per row at bounded degree, after the two histograms."""
    H = adjacency(X, edges)
    s_count = Counter(map(sum, edges))
    d_count = Counter(map(length, edges))
    out = {}
    for p in rows:
        a, b = p
        if b in H[a]:
            out[p] = 0
            continue
        s, d = sum(p), length(p)
        total = sums[s] - s_count[s] + diffs[d] - d_count[d]
        # p is the only pair counted in both histograms. It also occurs once in blocked.
        blocked = incident(p, {a, b} | H[a] | H[b], X) - edges
        assert p in blocked
        out[p] = total - 1 - len(blocked)
    return H, out


def pool_loads(quads, row_ids, idx, extra):
    """Independent reference evaluation. Remove every quad containing an added edge."""
    added = np.zeros_like(row_ids, dtype=bool)
    for x, y in extra:
        added[idx[x], idx[y]] = True
    alive = np.ones(len(quads), dtype=bool)
    slots = list(combinations(range(4), 2))
    for i, j in slots:
        alive &= ~added[quads[:, i], quads[:, j]]
    live = quads[alive]
    counts = np.zeros(4640, dtype=np.int64)  # index zero collects the non-rows
    for i, j in slots:
        counts += np.bincount(row_ids[live[:, i], live[:, j]], minlength=len(counts))
    return counts[1:]


def reduction(X, G, budget, excess):
    """Universal difference floors, fixed set W and the two families of outside edges."""
    lengths = sorted(set(map(length, excess)))
    max_edges = sum(budget.values()) // 2
    assert len(lengths) == 21 and max_edges == 3599
    floors = {}
    for d in lengths:
        # Different rows of this length have different sums.
        needs = sorted((e - 3 * (budget[a] + budget[b]) for (a, b), e in excess.items()
                        if b - a == d), reverse=True)
        for j in range(len(needs) + 1):
            if sum(max(0, v - j) for v in needs[j:]) <= max_edges - j:
                floors[d] = j
                break
    misses = {}
    for p in excess:
        a, b = p
        closed = {a, b} | G[a] | G[b]
        d = b - a
        misses[p] = len({pair(x, y) for x in closed for y in (x - d, x + d)
                         if y in X and y not in G[x] and pair(x, y) != p})
    cutoff = {p: excess[p] + misses[p] for p in excess}
    rows = {p for p in excess if floors[length(p)] < cutoff[p]}
    W = {x for p in rows for x in p}
    sums = set(map(sum, rows))
    assert len(excess) - len(rows) == 2330
    assert (len(rows), len(W), len(sums)) == (2309, 595, 973)
    both = by_length(X - W, G, lengths) & by_sum(X - W, G, sums)
    assert both == {(-16147, -14410)}
    W.add(-16147)
    D = by_length(X - W, G, lengths)
    F = by_sum(X - W, G, sums)
    assert D.isdisjoint(F) and (len(D), len(F)) == (14075, 39464)
    assert set(map(length, D)) == set(lengths) and set(map(sum, F)) == sums
    slots = sum(budget[x] for x in W)
    assert slots == 1660
    print("length:floor", " ".join(f"{d}:{floors[d]}" for d in lengths))
    print(f"{len(excess) - len(rows)} rows discharged, {len(rows)} retained, {len(W)} sites in W, "
          f"{slots} neighbour slots")
    print(f"outside: {len(D)} pairs in {len(lengths)} length classes, "
          f"{len(F)} in {len(sums)} sum classes, {len(D | F)} in total, no overlap")
    return floors, cutoff, rows, W, D, F


def check_branch(X, base, budget, excess, kernel, S, reference, sums, diffs, expected):
    """Project an LK47 state, then evaluate the reduced constraints on its two parts."""
    floors, cutoff, rows, W, D, F = kernel
    J = {p for p in S if not W.isdisjoint(p)}
    Y = S & (D | F)
    assert J.isdisjoint(Y) and (J | Y).isdisjoint(base)
    used = Counter(x for p in J | Y for x in p)
    assert all(used[x] <= budget[x] for x in X)
    profile = Counter(map(length, S))
    kept = Counter(map(length, J | Y))
    assert all(kept[d] == profile[d] >= floors[d] for d in floors)
    H, partial = star_loads(X, rows, base | J, sums, diffs)
    d_total = Counter(map(length, Y & D))
    s_total = Counter(map(sum, Y & F))
    active = {p for p in rows if kept[length(p)] < cutoff[p]}
    reduced = {}
    sizes = []
    for p in rows:
        if p in J:
            reduced[p] = 0
            continue
        a, b = p
        blocked = incident(p, (H[a] | H[b]) - W, X)
        blocked = {q for q in blocked if q in D or q in F}
        assert len(blocked) <= 30
        reduced[p] = partial[p] - d_total[b - a] - s_total[a + b] + len(blocked & Y)
        if p in active:
            sizes.append(len(blocked))
    assert all(reduced[p] == reference[p] for p in rows)
    _, lifted = star_loads(X, excess, base | J | Y, sums, diffs)
    assert all(lifted[p] == reduced[p] for p in rows)
    assert all(lifted[p] <= LIMIT for p in excess.keys() - active)
    failures = {p: n for p, n in lifted.items() if n > LIMIT}
    assert failures == {p: n for p, n in reference.items() if n > LIMIT}
    observed = (len(J), len(Y), len(S - J - Y), len(active), len(sizes), sum(sizes),
                max(sizes), len(failures), sum(n - LIMIT for n in failures.values()), max(lifted.values()))
    assert observed == expected, observed
    print(f"  incident {len(J)}, outside {len(Y)}, removed {len(S - J - Y)}, "
          f"active {len(active)}, unselected active {len(sizes)}")
    print(f"  correction terms {sum(sizes)}, at most {max(sizes)} per active row, "
          f"failures {len(failures)}, excess {observed[-2]}, maximum {observed[-1]}")
    return profile


def prices():
    data = {}
    for line in (HERE / 'mobterm_lk48_prices.txt').read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        tag, *values = line.split()
        *keys, value = map(int, values)
        if tag == 'BOX':
            i, = keys
            assert i not in data
            data[i] = (value, Counter(), Counter(), Counter())
            _, vertex, diff, row = data[i]
        else:
            target = {'V': vertex, 'D': diff, 'P': row}[tag]
            assert len(keys) == (2 if tag == 'P' else 1)
            key = tuple(keys) if tag == 'P' else keys[0]
            assert key not in target and value > 0
            target[key] = value
    assert set(data) == {181, 200}
    return data


def component_bound(X, budget, pairs):
    adj = adjacency(X, pairs)
    unseen = set(X)
    cap = 0
    while unseen:
        stack = [unseen.pop()]
        degree_sum = 0
        while stack:
            x = stack.pop()
            degree_sum += min(len(adj[x]), budget[x])
            new = adj[x] & unseen
            unseen -= new
            stack.extend(new)
        cap += degree_sum // 2
    return cap


def check_box(X, G, budget, excess, profile, certificate, expected):
    """Evaluate every subset in each sum class with integer prices."""
    radius, vertex, diff, row = certificate
    lengths = set(map(length, excess))
    low = {d: max(0, profile[d] - radius) for d in lengths}
    high = {d: profile[d] + radius for d in lengths}
    need = {p: e - 3 * (budget[p[0]] + budget[p[1]]) for p, e in excess.items()}
    sums = {sum(p) for p, g in need.items() if g > profile[length(p)]}
    assert vertex.keys() <= X and diff.keys() <= lengths and row.keys() <= excess.keys()
    assert all(sum(p) in sums for p in row)
    assert all(sum(row[p] for p in row if sum(p) == s) <= UNIT for s in sums)
    assert all(diff[d] + sum(row[p] for p in row if length(p) == d) <= UNIT for d in lengths)
    D, F = by_length(X, G, lengths), by_sum(X, G, sums)
    cap = component_bound(X, budget, D | F)
    groups = defaultdict(list)
    for p in D & F:
        groups[sum(p)].append(p)
    total = 0
    subsets = 0
    for s in sums:
        group = groups[s]
        assert len(group) <= 10
        best = None
        for n in range(len(group) + 1):
            for Q in combinations(group, n):
                subsets += 1
                missing = [p for p in group if p in need and p not in Q]
                z = max([0] + [need[p] - n - high[length(p)] for p in missing])
                cost = UNIT * z
                cost += sum(row[p] * max(0, need[p] - n - low[length(p)] - z) for p in missing)
                cost += sum(vertex[x] + vertex[y] + diff[y - x] for x, y in Q)
                if best is None or cost < best:
                    best = cost
        total += best
    lower = total + sum((UNIT - diff[d]) * low[d] for d in lengths)
    lower -= sum(vertex[x] * budget[x] for x in X)
    observed = (radius, len(sums), subsets, total, cap, lower)
    assert observed == expected, observed
    assert lower > UNIT * cap
    print(f"  radius {radius}, {len(sums)} sums, {subsets} subsets, total local price {total}")
    print(f"  contradiction in units of 1/{UNIT}: {lower} > {UNIT * cap}")


def main():
    sites, _, E, T4, cand_v = lk15.setup()
    X = set(sites)
    base = {tuple(sorted(p)) for p in E}
    G = adjacency(X, base)
    budget = {x: CAP - len(G[x]) for x in X}
    assert (len(X), len(base), T4, len(cand_v)) == (2473, 2583, LIMIT + 1, 5490)
    assert lk22.CAP == CAP and min(budget.values()) == 1 and max(budget.values()) == 3
    idx = {x: j for j, x in enumerate(sites)}
    cand, size, quads = lk15.build_pool(sites, E, cand_v)
    assert size == 6226269 and np.all(quads[:, :-1] < quads[:, 1:])
    pairs, L, ex, A, _, _ = lk19.system(sites, E, T4, cand, quads)
    del A
    assert sum(budget.values()) == 7199
    assert len(pairs) == 2493113 and len(L) == 4639 and int(ex.sum()) == 729150
    print(f"LK19: {size} four-sets, {len(pairs)} pairs, {len(L)} rows, excess {int(ex.sum())}", flush=True)
    row_ids = np.zeros((len(X), len(X)), dtype=np.int32)
    row_ids[pairs[L] // len(X), pairs[L] % len(X)] = np.arange(1, len(L) + 1)
    rows = [(sites[p // len(X)], sites[p % len(X)]) for p in pairs[L]]
    assert max(Counter(map(length, rows)).values()) == 1776
    excess = dict(zip(rows, map(int, ex)))
    sums, diffs = lk15.mobterm_lk.site_counts(sites)
    _, loads = star_loads(X, cand_v, base, sums, diffs)
    assert excess == {p: n - LIMIT for p, n in loads.items() if n > LIMIT}
    kernel = reduction(X, G, budget, excess)
    certificates = prices()
    expected = {
        181: ((915, 2493, 66, 278, 214, 63, 3, 41, 181, 1638), (6, 48, 14904, 506324, 3398, 3403072)),
        200: ((919, 2490, 77, 269, 209, 39, 3, 47, 200, 1614), (2, 41, 17940, 355984, 3399, 3401484)),
    }
    for i, (name, digest) in zip((181, 200), lk47.STATES, strict=True):
        print(f"LK47 S{i}", flush=True)
        extra, _ = lk47.read_state(name, digest, X, E, {x: len(G[x]) for x in X})
        S = set(extra)
        reference = dict(zip(rows, map(int, pool_loads(quads, row_ids, idx, S))))
        profile = check_branch(X, base, budget, excess, kernel, S, reference, sums, diffs, expected[i][0])
        check_box(X, G, budget, excess, profile, certificates[i], expected[i][1])
    print("Both boxes excluded. Cap 5 outside them remains open.")
    print("ALL CHECKS PASSED")


if __name__ == '__main__':
    start = time.monotonic()
    main()
    print(f"time {time.monotonic() - start:.2f} s, peak RSS "
          f"{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB", file=sys.stderr)
