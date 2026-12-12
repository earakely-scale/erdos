"""Arithmetic and finite graph checks for the squared-marginal estimate."""

from fractions import Fraction as F
from itertools import combinations


def retention_factor(q):
    return q*(2 + q**3)/3


def check_integral():
    for q in (F(1, 64), F(1, 3), F(1, 2), F(3, 4), F(1)):
        h = q*(1 - q)
        factor = retention_factor(q)
        integral = h - h**2/q + h**3/(3*q**2)
        assert 2*integral + (q - h)*(1 - h/q)**2 == factor
        assert factor - q**2 == q*(1 - q)**2*(q + 2)/3
        for p in (0, h/2, h, (h + q)/2, q):
            end = min(h, p)
            majorant = 2*p*end - end**2 + (q - h)*max(0, p - h)
            assert majorant == p**2 + max(0, p - h)*(q - p)
    assert F(".81649658")**2 < F(2, 3) < F(".81649659")**2
    print("Squared coefficient (2 + q^3)/3 tends to 2/3 as q decreases to zero.")


def check_graphs():
    """Enumerate all labelled graphs and all retention subsets on five integer sites."""
    sites = (1, 2, 4, 5, 7)
    weights = (1, 3, 2, 7, 4)
    n = len(sites)
    masks = range(1 << n)
    vertices = [[v for v in range(n) if mask & (1 << v)] for mask in masks]
    sizes = list(map(len, vertices))
    totals = [sum(weights[v] for v in chosen) for chosen in vertices]
    pairs = list(combinations(range(n), 2))
    edges = [(1 << v) | (1 << u) for v, u in pairs]
    distances = {}
    for v, u in pairs:
        distances.setdefault(sites[u] - sites[v], []).append((v, u))
    endpoint_excess = []
    for chosen in vertices:
        endpoint_counts = [sum((v in chosen) + (u in chosen) for v, u in row)
                           for row in distances.values()]
        endpoint_excess.append(sum(max(0, count - 2) for count in endpoint_counts))

    probabilities = {q: [q**k*(1 - q)**(n - k) for k in sizes]
                     for q in (F(1, 2), F(1, 3))}
    for graph in range(1 << len(edges)):
        graph_edges = [edge for j, edge in enumerate(edges) if graph & (1 << j)]
        independent = [mask for mask in masks if all(mask & e != e for e in graph_edges)]
        chosen, weighted = [], []
        for host in masks:
            available = [mask for mask in independent if mask & host == mask]
            chosen.append(max(available, key=sizes.__getitem__))
            weighted.append(max(totals[mask] for mask in available))
        budget = max(endpoint_excess[mask] for mask in independent)
        for q, probabilities_q in probabilities.items():
            factor = retention_factor(q)
            marginal = [sum(probabilities_q[j] for j in masks if chosen[j] & (1 << v))
                        for v in range(n)]
            mean = sum(probabilities_q[j]*weighted[j] for j in masks)
            assert mean <= q*q*weighted[-1] + q*(1 - q)*sum(weights)
            assert sum(w*p*p for w, p in zip(weights, marginal)) <= factor*weighted[-1]
            pair_counts = [sum(marginal[v]*marginal[u] for v, u in row)
                           for row in distances.values()]
            assert 2*sum(max(0, count - factor) for count in pair_counts) <= factor*budget
    print("Weighted means, squared marginals and distance excess pass on all 1,024 "
          "five-vertex graphs at q = 1/2 and 1/3.")
