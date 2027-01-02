"""Exact checks for the flat-component argument. Run with python3 -ISB check.py."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import floor, lcm


def check(condition, message="finite graph check failed"):
    if not condition:
        raise ValueError(message)


def exp_bounds(x, r=32):
    check(0 < x < r + 2)
    term = partial = F(1)
    for i in range(1, r + 1):
        term *= x / i
        partial += term
    return partial, partial + term * x / (r + 1) / (1 - x / (r + 2))


LOWER = '0.6381726863389514'
UPPER = '0.6381726863389515'


def constants():
    left, right = '1.2564312086261696', '1.2564312086261697'
    a, b = F(left), F(right)
    check(F(1, 2) < a < b)
    check(exp_bounds(a)[1] < 1 + 2*a and exp_bounds(b)[0] > 1 + 2*b)

    def square(x):
        return 4*x / (1 + 2*x)**2

    u, v = F(LOWER), F(UPPER)
    check(F("0.63817") < u < v < F('0.63818') and u**2 < square(b) < square(a) < v**2,
          "invalid v* enclosure")
    print(f'x* in ({left}, {right})')
    print(f'v* in ({LOWER}, {UPPER})')
    for k in (2, 3, 4, 8, 16, 32, 64, 100):
        # Beyond 3K the objective h(t)^2/t is less than 1/(3K).
        q = F(1, k)
        d, t = max(((1 - (1-q)**i)**2 / i, i) for i in range(1, 3*k+1))
        check(q/3 <= d <= q, "discrete tail or upper bound")
        # Truncating the positive series gives a lower bound for -log(1-q).
        log_lower = sum(q**i / i for i in range(1, 49))
        check(d <= u**2 * log_lower, "sampled comparison with v* failed")
        scaled = floor(d*k*10**12)
        print(f'K={k:3d} t={t:3d} floor(10^12 F(1/K)^2)={scaled}, log bound OK')
        if k == 3:
            check(d == D)


# q = 1/3 for graph checks. All squared quantities in units 1/S^2.
D = F(1, 3) * (1 - F(2, 3)**3)**2
S = lcm(*(t*3**t for t in range(1, 7)))
DS = int(D*S*S)
check(DS == D*S*S)
WEIGHT = {t: (3**t - 2**t)*(S//(t*3**t)) for t in range(1, 7)}


def subsets(xs):
    for i in range(len(xs)+1):
        yield from combinations(xs, i)


def labels(x, y):
    return ((0, y-x), (1, x+y))


def components(sites, edges):
    unseen = set(sites)
    while unseen:
        part = {min(unseen)}
        while True:
            layer = {v for u, v in edges if u in part} - part
            if not layer:
                break
            part |= layer
        unseen -= part
        yield part


def inspect(sites, edges, pairs, ordered, triples, quads, masks, theta, stats):
    loads = Counter(l for x, y in edges for l in labels(x, y))
    nonedges = set(ordered) - edges
    cap = max(Counter(l for x, y in nonedges for l in labels(x, y)).values(), default=0)
    pop = {l for l in loads if loads[l] >= theta}
    check(len(pop)*theta <= 2*len(edges))
    heavy = {(x, y) for x, y in edges if pop.intersection(labels(x, y))}
    check(heavy == {(y, x) for x, y in heavy})
    degree = max(Counter(x for x, y in edges).values(), default=0)
    radius = degree + 1
    bad = set()
    comp = {}
    weights = {}
    cliques = []
    for part in components(sites, heavy):
        size = len(part)
        good = all(pair in edges for pair in permutations(part, 2))
        if good:
            cliques.append(sum(1 << x for x in part))
            check(size*WEIGHT[size]**2 <= DS)
        else:
            bad |= part
            # Every vertex must see a nonedge within radius degree + 1.
            for x in part:
                ball = {x}
                for _ in range(radius):
                    ball |= {v for u, v in heavy if u in ball}
                check(any(p in nonedges for p in permutations(ball, 2)))
        for x in part:
            weights[x] = WEIGHT[size] if good else 0
            comp[x] = min(part)
    check(len(bad) <= cap*(1+len(pop))**(2*radius))
    # Direct independent-number DP, including all retained sets, gives a
    # stronger check than maximizing over independent Sidon subsets.
    hit_sum = 0
    for mask, mass, alpha in masks:
        hits = sum(bool(mask & block) for block in cliques)
        check(alpha <= hits + len(bad))
        hit_sum += mass*hits
    check(hit_sum*S == sum(weights.values())*3**len(sites))

    # Generate ordered exceptions directly by testing both orientations.
    exc = set()
    for x, u in edges:
        for y, v in ordered:
            if x == y:
                continue
            if u-x == v-y or x+u == y+v:
                if (x, u) not in heavy or (y, v) not in heavy:
                    exc.add((x, y))
                    exc.add((y, x))
    check(len(exc) <= 4*len(edges)*(cap+theta))
    free = {q for q in quads if not edges.intersection(combinations(q, 2))}
    costs = 4*len(edges)*(cap+theta) + len(edges) + 2*triples + 6*len(free)
    by_d = defaultdict(list)
    for x, y in pairs:
        by_d[y-x].append((x, y))
    total = 0
    for group in by_d.values():
        kept = set(group) - exc - edges
        marked = set()
        for p, r in combinations(kept, 2):
            four = set(p+r)
            if len(four) < 4 or tuple(sorted(four)) in free:
                marked.update((p, r))
        kept -= marked
        total += len(group)-len(kept)
        check(len({x for p in kept for x in p}) == 2*len(kept))
        check(len({comp[x] for p in kept for x in p}) <= 2)
        for (x, y), (u, v) in combinations(kept, 2):
            check((((x, u) in heavy and (y, v) in heavy) or
                    ((x, v) in heavy and (y, u) in heavy)))
        check(sum(weights[x]*weights[y] for x, y in kept) <= DS)
        check(sum(weights[x]*weights[y] for x, y in group) <= DS*(1+len(group)-len(kept)))
        stats['comparisons'] += len(kept)*(len(kept)-1)//2
    check(total <= costs)
    # Direct windows, using even the actual number of discards.
    M = max(sites, default=1)
    for width in (1, 3, M+1):
        windows = [sum(w for x, w in weights.items() if i-width < x <= i)
                   for i in range(1, M+width)]
        check(sum(windows) == width*sum(weights.values()))
        check(sum(z*z for z in windows) <= DS*width*(len(sites)+width-1+2*total))
        check(width*sum(weights.values())**2 <= DS*(M+width-1)*(len(sites)+width-1+2*total))
    stats['cases'] += 1
    stats['nonclique'] += bool(bad)
    stats['samples'] += len(masks)


def exhaustive():
    count = 0
    stats = {t: Counter() for t in (1, 2, 3, 7)}
    for sites in subsets(range(1, 7)):
        pairs = list(combinations(sites, 2))
        ordered = list(permutations(sites, 2))
        triples = sum(x+y == 2*z for x in sites for y in sites for z in sites)
        quads = [q for q in combinations(sites, 4) if q[0]+q[3] == q[1]+q[2]]
        sample = [(sum(1 << x for x in subset), 2**(len(sites)-len(subset)))
                  for subset in subsets(sites)]
        for chosen in subsets(pairs):
            edges = set(chosen) | {(v, u) for u, v in chosen}
            neighbors = {x: sum(1 << y for y in sites if (x, y) in edges) for x in sites}
            alpha = {0: 0}
            masks = []
            for mask, mass in sample:
                if mask:
                    x = mask.bit_length()-1
                    rest = mask ^ (1 << x)
                    alpha[mask] = max(alpha[rest], 1+alpha[rest & ~neighbors[x]])
                masks.append((mask, mass, alpha[mask]))
            for t in stats:
                inspect(sites, edges, pairs, ordered, triples, quads, masks, t, stats[t])
            count += 1
    check(count == 40069)
    for t, row in stats.items():
        print(f'theta={t}', *[f'{key}={row[key]}' for key in sorted(row)])
    check(stats[2]['comparisons'] > 0 and stats[1]['nonclique'] > 0)
    print('All checks passed.')


if __name__ == '__main__':
    constants()
    exhaustive()
