"""Exact check of BARRIER.md's label-class bound on DENSITY.md's replays.

For each replay: run the accepted refiner, take one induced three-vertex path in
every non-clique component, label each path by composing the (T5) steps of its
two edges, and check, for every label class, the inequality of BARRIER.md
Lemma 2 term by term: n_j - 1 <= act(P0) + cross(P0) + trip(P0) with trip = 0,
act(P0) < T4 and cross(P0) <= 2*Delta.  Prints t, r, |F| for comparison with
density.log.  Standard library only; deterministic output.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
import fastrefine
from density import make_host, WHEEL_EDGES, S1_EDGES
from reach_fastrefine import refine, thresholds


def induced_p3(comp, adj):
    """Lexicographically first induced path u-v-w (u < w) in comp, or None."""
    for v in sorted(comp):
        nb = sorted(adj[v])
        for u, w in combinations(nb, 2):
            if w not in adj[u]:
                return (u, v, w)
    return None


def step(x, y, pair):
    """The (T5) step from x to y witnessed by the recorded pair: ('R', s) or ('T', y - x)."""
    p, q = pair
    if x + y == p + q:
        return ("R", p + q)
    assert abs(x - y) == abs(p - q), ("no (T5) relation", x, y, pair)
    return ("T", y - x)


def compose(u, path_steps):
    """Label of the endpoint pair: ('sum', c) with u + w = c, or ('diff', c > 0) with |w - u| = c."""
    sign, shift = 1, 0              # w = sign * u + shift
    for kind, val in path_steps:
        if kind == "R":
            sign, shift = -sign, val - shift
        else:
            shift += val
    return ("sum", shift) if sign == -1 else ("diff", abs(shift))


def check(level, table, pools, with_helpers=False, graph="W5"):
    _, _, _, T4, _ = thresholds(level, table)
    order, graph_edges = {"W5": (6, WHEEL_EDGES), "S1": (9, S1_EDGES)}[graph]
    copies = T4 - 1 if with_helpers else T4
    host, target, marks, helpers, rows = make_host(pools, copies, with_helpers, order, graph_edges)
    live, adj, record, edges, origin, steps, _ = refine(host, target, level, table=table)

    # Rule-5-free run: every edge is a rule-4 Yes edge, so no triple was ever stored (trip = 0)
    # and the witnessing pairs are exactly the rule-4 recorded pairs.
    assert all(isinstance(tag, tuple) and tag[0] == "4yes" for tag in origin.values())
    witnesses = sorted({tag[1] for tag in origin.values()})
    r = len(witnesses)
    sums = {p + q for p, q in witnesses}
    diffs = {abs(p - q) for p, q in witnesses}
    kappa = len(sums) + 2 * len(diffs)
    delta = max((len(adj[v]) for v in live), default=0)

    paths = []
    for comp in sorted((sorted(c) for c in census.components(live, adj))):
        p3 = induced_p3(comp, adj)
        if p3 is not None:
            paths.append(p3)
    t = len(paths)

    classes = defaultdict(list)
    for u, v, w in paths:
        s1 = step(u, v, origin[frozenset((u, v))][1])
        s2 = step(v, w, origin[frozenset((v, w))][1])
        label = compose(u, [s1, s2])
        if label[0] == "sum":
            assert u + w == label[1]
        else:
            assert abs(w - u) == label[1]
        classes[label].append((u, w))
    K = len(classes)
    assert K <= kappa ** 2

    # Edge-free additive four-sets inside U: in a rule-5-free run these are exactly the active ones.
    quads = fastrefine.additive_quads(sorted(live))
    free = [q for q in quads if not any(b in adj[a] for a, b in combinations(q, 2))]
    load = defaultdict(int)
    for q in free:
        for pr in combinations(sorted(q), 2):
            load[pr] += 1
    assert max(load.values(), default=0) < T4          # rule 4 is ineligible at termination

    worst_slack = None
    max_class = 0
    for label, prs in sorted(classes.items()):
        n = len(prs)
        max_class = max(max_class, n)
        P0 = tuple(sorted(prs[0]))
        act = load[P0]
        cross = sum(1 for P in prs[1:] if any(y in adj[x] for x in P0 for y in P))
        assert cross <= 2 * delta
        # every other pair P of the class makes P0 + P an additive four-set inside U
        for P in prs[1:]:
            a, b = P0
            c, d = P
            assert a + b == c + d or abs(a - b) == abs(c - d)
        assert n - 1 <= act + cross, (label, n, act, cross)
        slack = act + cross - (n - 1)
        worst_slack = slack if worst_slack is None else min(worst_slack, slack)
    bound = K * (T4 + 2 * delta)
    assert t <= bound
    print(f"L={level} {table} pools={pools} helpers={'yes' if with_helpers else 'no'} {graph}: "
          f"t={t} |U|={len(live)} |F|={len(record)} r={r} Delta={delta} T4={T4} "
          f"kappa={kappa} K={K} max class={max_class} min slack={worst_slack} "
          f"bound K(T4+2Delta)={bound} 9r^2(T4+2Delta)={9 * r * r * (T4 + 2 * delta)}")
    return t, len(record), r


def negative_control():
    """Lowering the cap to act + cross - 1 must fail on the largest class of the L=6 replay."""
    try:
        _check_lowered()
    except AssertionError:
        print("negative control: lowered cap n_j - 1 <= act + cross - 1 fails as expected")
        return
    raise SystemExit("negative control did not fail")


def _check_lowered():
    level, table = 6, "ordinary"
    _, _, _, T4, _ = thresholds(level, table)
    host, target, marks, helpers, rows = make_host(1, T4)
    live, adj, record, edges, origin, _, _ = refine(host, target, level, table=table)
    quads = fastrefine.additive_quads(sorted(live))
    free = [q for q in quads if not any(b in adj[a] for a, b in combinations(q, 2))]
    load = defaultdict(int)
    for q in free:
        for pr in combinations(sorted(q), 2):
            load[pr] += 1
    classes = defaultdict(list)
    for comp in sorted(sorted(c) for c in census.components(live, adj)):
        p3 = induced_p3(comp, adj)
        if p3:
            u, v, w = p3
            classes[compose(u, [step(u, v, origin[frozenset((u, v))][1]),
                                step(v, w, origin[frozenset((v, w))][1])])].append((u, w))
    for prs in classes.values():
        P0 = tuple(sorted(prs[0]))
        cross = sum(1 for P in prs[1:] if any(y in adj[x] for x in P0 for y in P))
        assert len(prs) - 1 <= load[P0] + cross - 1


if __name__ == "__main__":
    check(6, "ordinary", 1)
    check(7, "ordinary", 1)
    check(6, "ordinary", 2)
    check(6, "ordinary", 1, with_helpers=True)
    check(7, "ordinary", 1, with_helpers=True)
    check(6, "ordinary", 1, with_helpers=True, graph="S1")
    negative_control()
    print("ALL CHECKS PASSED")
