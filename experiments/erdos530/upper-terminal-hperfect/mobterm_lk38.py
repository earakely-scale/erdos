"""Exact minimum maximum degree on LK18's admissible pairs at T4 = 1600.

Run python3 -IB mobterm_lk38.py. No search or solver is needed.
"""
import resource
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mobterm_lk15 as lk15
import mobterm_lk18 as lk18

CENTER = 19572
FIRST = (18044, 18235, 18426, 18617, 19563, 19581, 20527, 20718, 20909, 21100)
LAST = 21482
CAP = 14


def adjacency(sites, edges):
    adj = {x: set() for x in sites}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def completions(adj, a, b):
    """Yield c < d completing a < b to an edge-free additive four-set."""
    assert a < b
    if b in adj[a]:
        return
    blocked = adj[a] | adj[b] | {a, b}
    for c in adj:
        if c in blocked:
            continue
        for d in (a + b - c, c + (b - a)):
            if c < d and d in adj and d not in blocked and d not in adj[c]:
                yield c, d


def force(adj, optional, y, threshold):
    """With the edges of adj already present, prove {CENTER, y} mandatory."""
    a, b = sorted((CENTER, y))
    p = frozenset((a, b))
    assert p in optional
    load = disjoint = 0
    weights = {a: Counter(), b: Counter()}
    for c, d in completions(adj, a, b):
        load += 1
        if frozenset((c, d)) in optional:
            disjoint += 1
            continue
        for v in (a, b):
            for w in (c, d):
                if frozenset((v, w)) in optional:
                    weights[v][w] += 1

    def budget(v):
        slots = CAP - len(adj[v])
        assert slots >= 0
        return sum(sorted(weights[v].values(), reverse=True)[:slots])

    center, outer = budget(CENTER), budget(y)
    remaining = load - disjoint - center - outer
    print(f"{y:5} {load:5} {disjoint:5} {center:5} {outer:5} {remaining:5}")
    assert remaining >= threshold
    return p


def lower(sites, G, extra, threshold):
    adj = adjacency(sites, G)
    assert len(adj[CENTER]) == 4
    print("Cap 14, assuming the indicated edge absent")
    print("    y  load  disj   ctr outer   rem")
    forced = {force(adj, extra, y, threshold) for y in FIRST}
    assert len(forced) == 10
    adj = adjacency(sites, G | forced)
    assert len(adj[CENTER]) == CAP
    print("With the first ten edges present")
    forced.add(force(adj, extra - forced, LAST, threshold))
    # Unit multipliers on the eleven forced-edge cuts and the center degree row.
    assert len(forced) == 11 and all(CENTER in e for e in forced)
    assert len(forced) > CAP - 4
    print(f"At {CENTER}, 4 designated + {len(forced)} forced > {CAP}")


def upper(sites, G, extra, heavy, threshold):
    rows = (HERE / "mobterm_lk38_H.txt").read_text().splitlines()
    S = set()
    for line in rows:
        a, b = map(int, line.split())
        e = frozenset((a, b))
        assert a < b and e in extra and e not in S
        S.add(e)
    assert len(S) == 4041
    H = G | S
    assert G <= H and H - G == S
    adj = adjacency(sites, H)
    degrees = Counter(map(len, adj.values()))
    assert max(degrees) == 15
    loads = {(a, b): sum(1 for _ in completions(adj, a, b)) for a, b in heavy}
    assert len(loads) == 5490 and max(loads.values()) < threshold
    top = max(loads, key=loads.get)
    print(f"H: {len(G)} designated + {len(S)} heavy = {len(H)} edges")
    print(f"Degrees: {sorted(degrees.items())}")
    print(f"Maximum over {len(loads)} heavy pairs: {loads[top]} at {top}, "
          f"attained {sum(x == loads[top] for x in loads.values())} times")


def main():
    start = time.monotonic()
    sites, D, G, threshold, heavy = lk15.setup()
    lk18.part_k(sites, D, G)
    extra = set(map(frozenset, heavy)) - G
    assert len(extra) == 4879 and threshold == 1600
    lower(sites, G, extra, threshold)
    upper(sites, G, extra, heavy, threshold)
    print("Outcome (a): minimum maximum degree = 15")
    print("ALL CHECKS PASSED")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{time.monotonic() - start:.2f} s, peak RSS {rss} KiB", file=sys.stderr)


if __name__ == "__main__":
    main()
