"""Which graphs of the allrules.py runs are covered by a proof elsewhere?  [exact, brute force]

For each graph, print (i) an odd hole or odd antihole of length >= 5 if one exists (none means the
graph is perfect, by the strong perfect graph theorem, so ../greedy/NOTES.md and ../cmax/NOTES.md
Cor. 3 already prove the clique value for every rule on it), and (ii) whether it has a clique cutset
(a clique Q, possibly empty, with G - Q disconnected).  An imperfect graph with no clique cutset that
is not C5 or C7 lies outside the class of ../cmax/NOTES.md Cor. 3: an induced subgraph of a
clique-sum with both sides proper has a clique cutset, so such a graph would have to be an induced
subgraph of a perfect graph, C5 or C7.  (iii) Whether the graph is in that class.  The class is
closed under induced subgraphs and clique-sums, so G is in it iff both pieces G[C + Q], G[rest + Q]
of one clique-cutset split are; the recursion ends at graphs with no clique cutset, which are in the
class iff they are perfect, C5 or C7.

Usage: python3 -B odd_holes.py GRAPH...   (graph names as in allrules.py; well under 1 s)
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from allrules import graph


def odd_hole_or_antihole(n, E):
    A = {frozenset(e) for e in E}
    for k in range(5, n + 1, 2):
        for S in itertools.combinations(range(n), k):
            for comp in (False, True):
                ed = lambda a, b: (frozenset((a, b)) in A) != comp
                if any(sum(ed(a, b) for b in S if b != a) != 2 for a in S):
                    continue
                seen, stack = {S[0]}, [S[0]]          # 2-regular: a k-cycle iff connected
                while stack:
                    a = stack.pop()
                    for b in S:
                        if b not in seen and ed(a, b):
                            seen.add(b); stack.append(b)
                if len(seen) == k:
                    return f"odd {'antihole' if comp else 'hole'} of length {k} on {S}"
    return None


def induced(V, E):
    """Relabel the induced subgraph on the vertex list V as (len(V), edges)."""
    ix = {v: i for i, v in enumerate(V)}
    return len(V), [(ix[a], ix[b]) for a, b in E if a in ix and b in ix]


def clique_cutset(n, E):
    """A clique Q with G - Q disconnected and the vertex set of one component of G - Q, or None."""
    A = {frozenset(e) for e in E}
    for r in range(n - 1):
        for Q in itertools.combinations(range(n), r):
            if any(frozenset(p) not in A for p in itertools.combinations(Q, 2)):
                continue
            rest = [v for v in range(n) if v not in Q]
            seen, stack = {rest[0]}, [rest[0]]
            while stack:
                a = stack.pop()
                for b in rest:
                    if b not in seen and frozenset((a, b)) in A:
                        seen.add(b); stack.append(b)
            if len(seen) < len(rest):
                return Q, sorted(seen)
    return None


def in_cmax_class(n, E):
    """Membership in the class of ../cmax/NOTES.md Cor. 3 (see the module docstring)."""
    if odd_hole_or_antihole(n, E) is None:
        return True
    if n in (5, 7) and len(E) == n and \
            odd_hole_or_antihole(n, E).startswith(f"odd hole of length {n} "):
        return True                                   # n edges forming an n-hole: C5 or C7 itself
    cut = clique_cutset(n, E)
    if cut is None:
        return False
    Q, comp = cut
    other = [v for v in range(n) if v not in comp and v not in Q]
    return in_cmax_class(*induced(sorted(comp) + list(Q), E)) and \
        in_cmax_class(*induced(other + list(Q), E))


if __name__ == "__main__":
    for name in sys.argv[1:]:
        n, E = graph(name)
        h, q = odd_hole_or_antihole(n, E), clique_cutset(n, E)
        print(f"{name:14s} n={n} |E|={len(E)}: {h or 'no odd hole or antihole (perfect)'}; "
              f"clique cutset: {'none' if q is None else q[0]}; in the class of ../cmax Cor. 3: "
              f"{in_cmax_class(n, E)}", flush=True)
