"""Lever (c) of t-9360b38449: exact first moments of the surviving independence number.

For a graph G with a maximum independent set S (the seed) and outsiders U \\ S, retain each
vertex with probability q = 1 - delta.  Define the per-outsider charge
    phi(G) = (E alpha(G_q) - q*alpha(G)) / (q*delta*(n - alpha(G))).
Lemma 2 of upper-threshold section 5 (first-moment form) says phi(G) <= 1, with equality for
matchings plus isolates.  Everything in Part 1 and Part 2 is exact (Fractions).

Part 1: exhaustive enumeration over all 2^n retention sets for small graphs.
Part 2: exact run-sum formula for long alternating paths seed-outsider-...-seed, whose charge
        tends to 1/(1+q); the limit is checked exactly in closed form.
Part 3: what a weighted deletion lemma must deliver: the largest admissible charge
        phi_max(c) = 1/(s*(1-c^2)) and the largest matched fraction theta for each mix.
"""
from fractions import Fraction as Fr
from itertools import combinations

S_SLOPE = Fr(2880000, 391819)  # slope s of upper-slope-floor section 2.1


def alpha_mask(adj, mask):
    """Maximum independent set size of the induced graph on the vertex bitmask."""
    if mask == 0:
        return 0
    v = (mask & -mask).bit_length() - 1
    rest = mask & ~(1 << v)
    # either v is not used, or v is used and its neighbours are removed
    without = alpha_mask(adj, rest)
    with_v = 1 + alpha_mask(adj, rest & ~adj[v])
    return max(without, with_v)


def exact_mean_alpha(n, edges, q):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    d = 1 - q
    total = Fr(0)
    for mask in range(1 << n):
        k = bin(mask).count("1")
        total += q ** k * d ** (n - k) * alpha_mask(adj, mask)
    return total, alpha_mask(adj, (1 << n) - 1)


def charge(n, edges, q):
    mean, al = exact_mean_alpha(n, edges, q)
    d = 1 - q
    lemma_mean = q * al + q * d * (n - al)
    return (mean - q * al) / (q * d * (n - al)), mean, lemma_mean, al


def alt_cycle(k):
    # vertices 0..2k-1, even = seeds, odd = outsiders
    return 2 * k, [(i, (i + 1) % (2 * k)) for i in range(2 * k)]


def alt_path(k):
    # seed-outsider-...-seed with k outsiders: 2k+1 vertices
    return 2 * k + 1, [(i, i + 1) for i in range(2 * k)]


def private_star(dg):
    # one outsider (vertex 0) with dg private seed neighbours
    return dg + 1, [(0, i) for i in range(1, dg + 1)]


def clique(p):
    return p, list(combinations(range(p), 2))


def main():
    qs = [("1-1/s", 1 - 1 / S_SLOPE), ("81/100 (c=0.9)", Fr(81, 100))]
    print("Part 1: exact enumeration, phi = per-outsider charge / (q*delta); Lemma 2 needs phi <= 1")
    graphs = [("K2 (matching edge)", *clique(2)), ("K3 (fibre clique p=3)", *clique(3)),
              ("K4 (fibre clique p=4)", *clique(4))]
    graphs += [(f"star, outsider with {dg} private seeds", *private_star(dg)) for dg in (2, 3)]
    graphs += [(f"alternating cycle C{2*k}", *alt_cycle(k)) for k in (2, 3, 4, 5, 6, 7)]
    graphs += [(f"alternating path P{2*k+1}", *alt_path(k)) for k in (1, 2, 3, 4, 5, 6)]
    ok = True
    for qname, q in qs:
        d = 1 - q
        print(f"  q = {qname} = {float(q):.6f}")
        for name, n, edges in graphs:
            phi, mean, lemma_mean, al = charge(n, edges, q)
            ok &= mean <= lemma_mean
            print(f"    {name:40s} alpha={al:2d} n={n:2d}  phi={float(phi):.6f}  "
                  f"E alpha={float(mean):.6f} <= lemma {float(lemma_mean):.6f}: {mean <= lemma_mean}")
        # closed forms checked exactly
        phi2, *_ = charge(*clique(2), q)
        ok &= phi2 == 1
        for p in (3, 4):
            php, *_ = charge(*clique(p), q)
            ok &= php == (d - d ** p) / ((p - 1) * q * d)
        for dg in (2, 3):
            phs, *_ = charge(*private_star(dg), q)
            ok &= phs == d ** (dg - 1)
    print("  closed forms: K2 -> 1, K_p -> (delta-delta^p)/((p-1) q delta), private star -> delta^(deg-1):", ok)

    print("\nPart 2: long alternating paths (each outsider has two seed neighbours, seeds shared)")
    # A path on N vertices with i.i.d. retention: alpha = sum over maximal runs of ceil(len/2).
    # For P_{2k+1} with seeds at even positions, alpha(P) = k+1.  Exact mean by run decomposition.
    for qname, q in qs:
        d = 1 - q
        lim = 1 / (1 + q)
        print(f"  q = {qname}: limit 1/(1+q) = {float(lim):.6f}")
        for k in (1, 3, 10, 30, 100, 300):
            N = 2 * k + 1
            mean = Fr(0)
            for i in range(N):
                for j in range(1, N - i + 1):
                    p = q ** j
                    if i > 0:
                        p *= d
                    if i + j < N:
                        p *= d
                    mean += p * ((j + 1) // 2)
            phi = (mean - q * (k + 1)) / (q * d * k)
            # exact identity: phi_k = 1/(1+q) + (correction of order 1/k)
            print(f"    k={k:4d}  phi={float(phi):.6f}  k*(phi - 1/(1+q))={float(k * (phi - lim)):.6f}")
        # exact infinite-run density: sum_j delta^2 q^j ceil(j/2) = q/2 + q*delta/(2(1+q)) per site
        # (geometric sums); check the closed form against a long partial sum bound
        partial = sum(d * d * q ** j * ((j + 1) // 2) for j in range(1, 400))
        closed = q / 2 + q * d / (2 * (1 + q))
        tail_ok = 0 <= closed - partial < Fr(1, 10 ** 12)
        ok &= tail_ok
        print(f"    per-site run density closed form q/2 + q*delta/(2(1+q)) vs partial sum: tail < 1e-12: {tail_ok}")

    print("\nPart 3: what a weighted deletion lemma must deliver at the current slope s")
    print("  With charge q*delta*phi per outsider on the line region x + t/s <= 1 (corner (1,0) included),")
    print("  retention q = c^2 works iff delta*phi <= 1/s, i.e. phi <= phi_max = 1/(s(1-c^2)).")
    print("  theta = largest matched fraction (phi=1) when the other outsiders have charge phi_0.")
    print(f"  {'c':>5s} {'phi_max':>8s} {'th(priv2)':>9s} {'th(cycle)':>9s} {'th(K3)':>9s}")
    for c in (Fr(92, 100), Fr(91, 100), Fr(9, 10), Fr(88, 100), Fr(85, 100)):
        q = c * c
        d = 1 - q
        pm = 1 / (S_SLOPE * d)
        row = []
        for phi0 in (d, 1 / (1 + q), (1 + d) / 2):
            th = (pm - phi0) / (1 - phi0)
            row.append(min(max(th, Fr(0)), Fr(1)) if pm >= phi0 else None)
        cells = " ".join(f"{float(x):9.3f}" if x is not None else f"{'none':>9s}" for x in row)
        print(f"  {float(c):5.2f} {float(pm):8.4f} {cells}")
    # uniform structures: solve q = 1 - 1/(s*phi(q)) exactly where possible
    q_cyc = (S_SLOPE - 1) / (S_SLOPE + 1)
    assert q_cyc == 1 - (1 + q_cyc) / S_SLOPE
    print(f"  all outsiders in long alternating paths/cycles: q = (s-1)/(s+1) = {float(q_cyc):.6f}, "
          f"c = {float(q_cyc) ** 0.5:.6f}")
    lo, hi = 0.5, 1.0
    s = float(S_SLOPE)
    for _ in range(200):
        mid = (lo + hi) / 2
        dd = 1 - mid
        if dd * (1 + dd) / 2 <= 1 / s:
            hi = mid
        else:
            lo = mid
    print(f"  all outsiders in fibre triangles K3 (float bisection): c = {hi ** 0.5:.6f}")
    lo, hi = 0.5, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        dd = 1 - mid
        if dd * dd <= 1 / s:
            hi = mid
        else:
            lo = mid
    print(f"  all outsiders with two private seeds (float bisection): c = {hi ** 0.5:.6f}")
    print("\nALL EXACT CHECKS PASS" if ok else "\nEXACT CHECK FAILED")


if __name__ == "__main__":
    main()
