#!/usr/bin/env python3
"""DENSITY4_TAIL (Erdős #530, BOUND part P6i): exact check of the tail bound
for N(Δ) = #{p in X : p+Δ in X}, X a uniform w-subset of {0..P-1}.

Exact distribution by residue chains mod Δ: the positions split into Δ paths
p ≡ c (mod Δ); N(Δ) is the total number of adjacent selected pairs on them.
A binary string of length L with k ones in r runs has k - r adjacent pairs,
and there are C(k-1, r-1) C(L-k+1, r) such strings.

Checks, for every 2 ≤ P ≤ PMAX, 2 ≤ w ≤ P, 1 ≤ Δ ≤ P-1, with
mu = E N(Δ) = (P-Δ) w (w-1) / (P (P-1)):
  (M) E N(Δ) == mu exactly (Fractions);
  (A) Pr[N(Δ) ≥ t] ≤ exp(-mu/2) (e mu / t)^(t/2) for every integer t ≥ max(1, mu)
      [Theorem 1 of DENSITY4_TAIL.md];
  (B) E exp(λ N) ≤ exp((mu/2)(exp(2λ) - 1)) for λ in LAMBDAS
      [Lemma 2, the MGF bound used in the union bound];
  (C) reported, not asserted: how often the independent-pairs MGF
      exp(mu (exp(λ) - 1)) fails (the factor 1/2, 2λ is not cosmetic).
Then evaluates the union-bound P of Theorem 3 on the ordinary-table rows.
stdlib only; run with assertions on.
"""
import math
import resource
import sys
import time
from fractions import Fraction

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

PMAX = 60
LAMBDAS = (0.05, 0.1, 0.25, 0.5, 1.0, 2.0)
REL = 1e-12  # float slack on the bound side only


def chain_table(L):
    """tab[k][a] = # binary strings of length L with k ones, a adjacent pairs."""
    tab = [[0] * max(1, L) for _ in range(L + 1)]
    tab[0][0] = 1
    for k in range(1, L + 1):
        for r in range(1, k + 1):
            c = math.comb(k - 1, r - 1) * math.comb(L - k + 1, r)
            if c:
                tab[k][k - r] += c
    for k in range(L + 1):
        assert sum(tab[k]) == math.comb(L, k)
    return tab


def joint(P, D):
    """dist[k][a] = # k-subsets of {0..P-1} with exactly a pairs (p, p+D)."""
    dist = {(0, 0): 1}
    for c in range(D):
        L = len(range(c, P, D))
        tab = chain_table(L)
        new = {}
        for (k0, a0), v in dist.items():
            for k1 in range(L + 1):
                row = tab[k1]
                for a1, u in enumerate(row):
                    if u:
                        key = (k0 + k1, a0 + a1)
                        new[key] = new.get(key, 0) + v * u
        dist = new
    out = [dict() for _ in range(P + 1)]
    for (k, a), v in dist.items():
        out[k][a] = v
    return out


def tail_bound(mu, t):
    if mu == 0:
        return 0.0
    return math.exp(-mu / 2 + (t / 2) * math.log(math.e * mu / t))


def main():
    t0 = time.time()
    n_pts = n_tail = n_mgf = 0
    worst_tail = (float("inf"), None)   # min bound / prob over prob > 0
    worst_mgf = (float("inf"), None)
    naive_fail = 0
    naive_worst = (float("inf"), None)
    tight = 0  # tail checks with bound/prob < 1 + 1e-6
    for P in range(2, PMAX + 1):
        for D in range(1, P):
            dist = joint(P, D)
            for w in range(2, P + 1):
                tot = math.comb(P, w)
                row = dist[w]
                assert sum(row.values()) == tot
                mu = Fraction((P - D) * w * (w - 1), P * (P - 1))
                mean = Fraction(sum(a * v for a, v in row.items()), tot)
                assert mean == mu, (P, w, D, mean, mu)
                muf = float(mu)
                n_pts += 1
                amax = max(row)
                # (A) tails
                cum = 0
                tails = {}
                for a in range(amax, -1, -1):
                    cum += row.get(a, 0)
                    tails[a] = cum
                for t in range(max(1, math.ceil(mu)), amax + 1):
                    prob = tails[t] / tot
                    b = tail_bound(muf, t)
                    n_tail += 1
                    assert prob <= b * (1 + REL), (P, w, D, t, prob, b)
                    r = b / prob
                    if t > mu and r < worst_tail[0]:
                        worst_tail = (r, (P, w, D, t, prob, b))
                    if t > mu and r < 1 + 1e-6:
                        tight += 1
                # (B) MGF, and (C) the naive one
                for lam in LAMBDAS:
                    lm = math.log(sum(v * math.exp(lam * a) for a, v in row.items()) / tot)
                    lb = (muf / 2) * math.expm1(2 * lam)
                    n_mgf += 1
                    assert lm <= lb + REL * max(1.0, lb), (P, w, D, lam, lm, lb)
                    if lb - lm < worst_mgf[0]:
                        worst_mgf = (lb - lm, (P, w, D, lam))
                    ln = muf * math.expm1(lam)
                    if lm > ln + REL * max(1.0, ln):
                        naive_fail += 1
                        if ln - lm < naive_worst[0]:
                            naive_worst = (ln - lm, (P, w, D, lam))
        print(f"P={P:2d} done, {time.time() - t0:7.1f} s", file=sys.stderr)

    print("== exact checks (P <= %d, all 2 <= w <= P, 1 <= Delta <= P-1) ==" % PMAX)
    print(f"(P,w,Delta) points: {n_pts}; mean E N == mu exactly at all of them")
    print(f"(A) tail checks Pr[N>=t] <= exp(-mu/2)(e mu/t)^(t/2), t >= max(1,mu): {n_tail}, failures 0")
    r, x = worst_tail
    print(f"    at t = mu the bound is exactly 1; over t > mu: min bound/prob = {r:.6f} at (P,w,Delta,t) = {x[:4]}, prob = {x[4]:.6e}, bound = {x[5]:.6e}")
    print(f"    checks with t > mu and bound/prob < 1+1e-6: {tight}")
    print(f"(B) MGF checks E e^(lam N) <= exp((mu/2)(e^(2 lam)-1)), lam in {LAMBDAS}: {n_mgf}, failures 0")
    r, x = worst_mgf
    print(f"    min log(bound) - log(MGF) = {r:.6f} at (P,w,Delta,lam) = {x[:4]}")
    print(f"(C) naive MGF exp(mu(e^lam-1)) fails at {naive_fail} of {n_mgf} (P,w,Delta,lam) points")
    if naive_fail:
        r, x = naive_worst
        print(f"    worst log(naive) - log(MGF) = {r:.6f} at (P,w,Delta,lam) = {x[:4]}")

    print()
    print("== Theorem 3: union-bound P (worst case H = 6(k-1), theta = T/2, ordinary table h = 3) ==")
    print("P_markov = 36 k w^2 * w(w-1) H / theta;  P_chernoff = e w(w-1) H / theta * (36 k w^2)^(12/theta)")
    print("P_h6=0   = same with exponent 2/theta and H = k-1 (pairs with no m=6 pool)")
    print(f"{'L':>3} {'T':>4} {'w':>4} {'k':>3} {'H':>4} {'P_markov/T':>12} {'P_chernoff/T':>13} {'P_h6=0/T':>10}")
    for L in (4, 6, 8, 10, 16, 32):
        T = L * L
        w = T - 3
        theta = T / 2
        for k in (2, 4, 8, 64):
            H = 6 * (k - 1)
            n = 36 * k * w * w
            pm = n * w * (w - 1) * H / theta
            pc = math.e * w * (w - 1) * H / theta * n ** (12 / theta)
            p1 = math.e * w * (w - 1) * (k - 1) / theta * n ** (2 / theta)
            print(f"{L:>3} {T:>4} {w:>4} {k:>3} {H:>4} {pm / T:>12.4g} {pc / T:>13.4g} {p1 / T:>10.4g}")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"peak RSS {rss} kB, {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
