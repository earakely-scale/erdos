"""Erdős #441: compare g(N) with the size of Erdős' construction for small N.

g(N) is the largest A ⊆ {1, …, N} with lcm(a, b) ≤ N for all a, b ∈ A (a maximum clique in the
graph on {1, …, N} joining a, b when lcm(a, b) ≤ N). Erdős' construction is all a with 2a² ≤ N
together with the even a with a² ≤ 2N (FC `Erdos441.erdosConstruction`).

Usage: python3 g441.py [Nmax]   (default 60; about a second)
Prints every N ≤ Nmax where the two sizes differ, with a maximum set and the construction.
For Nmax = 60 the differing N are 1 and 4..60. The Lean proof uses N = 12: the divisors
{1, 2, 3, 4, 6, 12} against the construction {1, 2, 4}.
"""
from math import gcd
import sys


def lcm(a, b):
    return a * b // gcd(a, b)


def construction(N):
    return [a for a in range(1, N + 1) if 2 * a * a <= N or (a % 2 == 0 and a * a <= 2 * N)]


def g_witness(N):
    """A maximum admissible set, by branch and bound."""
    V = range(1, N + 1)
    adj = {a: {b for b in V if b != a and lcm(a, b) <= N} for a in V}
    best = []

    def rec(R, P):
        nonlocal best
        if len(R) + len(P) <= len(best):
            return
        if not P:
            best = list(R)
            return
        for v in sorted(P, key=lambda v: -len(adj[v] & P)):
            rec(R + [v], P & adj[v])
            P = P - {v}
            if len(R) + len(P) <= len(best):
                return

    rec([], set(V))
    return sorted(best)


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    differ = []
    for N in range(1, nmax + 1):
        B, C = g_witness(N), construction(N)
        assert all(lcm(a, b) <= N for a in B for b in B)
        if len(B) != len(C):
            differ.append(N)
            print(N, "g =", len(B), "construction =", len(C), B, C)
    print("differing N:", differ)


if __name__ == "__main__":
    main()
