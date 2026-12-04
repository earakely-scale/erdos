"""Census of dense hosts at successive jumps in the interval's Sidon maximum."""
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import or_

from certificates import bits, cannot_extend, catalogue, members, placements
from hosts import BOXES

# Use the first successful hole budget, or four holes if there is no success.
# The 73-point negative control goes one hole further.
TARGETS = {7: (4, 10), 12: (5, 15), 18: (6, 21), 26: (7, 29), 35: (8, 38),
           45: (9, 48), 56: (10, 57), 73: (11, 77), 86: (12, 88), 107: (13, 110)}


def hitting_sets(patterns, diameter, budget):
    """All exactly budget-point sets meeting every pattern, listed once."""
    hits = set()
    pool = (1 << (diameter + 1)) - 1

    def visit(unhit, holes, left):
        if not unhit:
            for extra in combinations(members(pool ^ holes), left):
                hits.add(tuple(members(holes | bits(extra))))
        elif left:
            for x in members(unhit[0]):
                bit = 1 << x
                visit([p for p in unhit if not p & bit], holes | bit, left - 1)

    visit(patterns, 0, budget)
    return [list(h) for h in sorted(hits)]


def census(n, k, diameter, shapes):
    assert min(shape[-1] for shape in shapes) == n - 1
    assert all(cannot_extend(range(diameter + 1), p) for p in placements(shapes, diameter))
    counts = []
    for d in range(n - 1, diameter + 1):
        patterns = placements(shapes, d)
        budget = d + 1 - n
        hits = hitting_sets(patterns, d, budget)
        for holes in hits:
            occupied = ((1 << (d + 1)) - 1) ^ bits(holes)
            assert max((p & occupied).bit_count() for p in patterns) == k-1
        counts.append({"holes": budget, "hosts": comb(d+1, budget),
                       "placements": len(patterns), "exceptional": hits})
    return counts


def verify_census(row):
    """Independently scan hole combinations in index order, including zero holes."""
    n = row["n"]
    cert = row["proof"]
    k, shapes = cert["marks"], cert["shapes"]
    if n <= 18:
        # Compare the native pruning against a plain scan of all anchored tuples.
        raw = []
        for tail in combinations(range(1, cert["diameter"] + 1), k-1):
            marks = (0, *tail)
            sums = {a+b for a, b in combinations_with_replacement(marks, 2)}
            if len(sums) == comb(k+1, 2):
                raw.append(list(marks))
        assert raw == shapes
    for c in row["window"]:
        m = n + c["holes"]
        patterns = placements(shapes, m-1)
        # Bit i records incidence with placement i, transposing the search input.
        covers = [sum(1 << i for i, p in enumerate(patterns) if p & (1 << x))
                  for x in range(m)]
        full = (1 << len(patterns)) - 1
        actual = [list(h) for h in combinations(range(m), c["holes"])
                  if reduce(or_, map(covers.__getitem__, h), 0) == full]
        assert len(patterns) == c["placements"] and comb(m, c["holes"]) == c["hosts"]
        assert actual == c["exceptional"]


def near_rows(n, binaries):
    k, diameter = TARGETS[n]
    shapes = catalogue(binaries["rulers"], k, diameter)
    counts = census(n, k, diameter, shapes)
    # Prefer the fewest runs of holes, then the lexicographically first choice.
    final = counts[-1]
    if final["exceptional"]:
        holes = min(final["exceptional"],
                    key=lambda h: (sum(y > x+1 for x, y in zip(h, h[1:])), h))
    else:
        start = n // 2
        holes = list(range(start, start + final["holes"]))
    base_proof = {"method": "catalogue", "marks": k, "diameter": diameter, "shapes": shapes}
    patterns = placements(shapes, diameter)
    host = sorted(set(range(diameter + 1)).difference(holes))
    mask = bits(host)
    witness = max((p & mask for p in patterns), key=int.bit_count)
    upper = k - bool(final["exceptional"])
    survivors = sum(p & mask == p for p in patterns)
    assert witness.bit_count() == upper
    yield {"n": n, "family": "targeted holes", "id": "window-best", "host": host,
           "witness": list(members(witness)), "upper": upper, "window": counts,
           "proof": {**base_proof, "survivors": survivors}}
    if n not in BOXES:
        fits = placements(shapes, n-1)
        yield {"n": n, "family": "interval", "id": "interval", "host": list(range(n)),
               "witness": list(members(fits[0])), "upper": k,
               "proof": {**base_proof, "survivors": len(fits)}}
