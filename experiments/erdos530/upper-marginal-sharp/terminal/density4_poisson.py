#!/usr/bin/env python3
"""DENSITY4_POISSON (Erdős #530, BOUND part P6r): the Poisson(mu) MGF bound
E exp(λN) ≤ exp(mu (e^λ - 1)) for N = N(Δ) = #{p in X : p+Δ in X},
X a uniform w-subset of {0..P-1}, mu = E N = (P-Δ) w (w-1) / (P (P-1)).

Route (DENSITY4_POISSON.md, Lemma 1): with x = e^λ - 1 ≥ 0,
    E exp(λN) = Σ_m x^m E[(N)_m]/m!,   exp(mu x) = Σ_m x^m mu^m/m!,
so the FACTORIAL-MOMENT bound
    (F)  E[(N)_m] ≤ mu^m   for every m ≥ 1
implies the MGF bound for EVERY λ ≥ 0 at once. (F) is checked here in exact
integers: tot·den^m·E[(N)_m] ≤ tot·num^m with mu = num/den, tot = C(P,w).

Grids:
  G1  every 2 ≤ P ≤ 60, 2 ≤ w ≤ P, 1 ≤ Δ ≤ P-1, all m (distribution from
      density4_tail.joint, imported unchanged).
  G2  sparse, P in PS2 up to 256, Δ in a spread of values, 2 ≤ w ≤ WMAX2,
      all m (distribution from joint_trunc below, which truncates the
      subset size at WMAX2; it is asserted equal to density4_tail.joint on
      every (P, Δ) with P ≤ 40, k ≤ WMAX2).
  G3  Δ = 1 closed form: N ~ Hypergeometric(P, w-1, w) asserted against
      joint for P ≤ 60 (Lemma 2 of the note).
Also reports (not deciding anything) the float log-gap
  log E e^{λN} - mu (e^λ - 1) at λ in LAMBDAS on G1 and G2.
stdlib only; run with assertions on: python3 -IB density4_poisson.py
"""
import math
import os
import resource
import sys
import time

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from density4_tail import joint, chain_table  # noqa: E402  (unchanged)

PMAX1 = 60
PS2 = (64, 100, 128, 150, 200, 256)
WMAX2 = 24
LAMBDAS = (0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 3.0, 4.0)


def deltas2(P):
    ds = {1, 2, 3, 4, 5, 7, 8, 10, 16, P // 8, P // 5, P // 4, P // 3,
          P // 3 + 1, P // 2 - 1, P // 2, P // 2 + 1, P - 2, P - 1}
    return sorted(d for d in ds if 1 <= d <= P - 1)


def joint_trunc(P, D, K):
    """dist[k][a] = # k-subsets (k ≤ K) of {0..P-1} with a pairs (p, p+D)."""
    dist = {(0, 0): 1}
    tabs = {}
    for c in range(D):
        L = len(range(c, P, D))
        if L not in tabs:
            tabs[L] = chain_table(L)
        tab = tabs[L]
        new = {}
        for (k0, a0), v in dist.items():
            for k1 in range(min(L, K - k0) + 1):
                for a1, u in enumerate(tab[k1]):
                    if u:
                        key = (k0 + k1, a0 + a1)
                        new[key] = new.get(key, 0) + v * u
        dist = new
    out = [dict() for _ in range(K + 1)]
    for (k, a), v in dist.items():
        out[k][a] = v
    return out


def check_point(P, D, w, d, stats):
    """Exact (F) for all m; float log-gap report. d = {a: count}."""
    tot = math.comb(P, w)
    assert sum(d.values()) == tot
    num, den = (P - D) * w * (w - 1), P * (P - 1)
    g = math.gcd(num, den)
    num, den = num // g, den // g
    # mean exact: tot * den * E N == tot * num
    assert sum(a * v for a, v in d.items()) * den == tot * num
    amax = max(d)
    for m in range(2, amax + 1):
        fm = sum(math.perm(a, m) * v for a, v in d.items() if a >= m)
        lhs, rhs = fm * den ** m, tot * num ** m
        assert lhs <= rhs, ("(F) fails", P, w, D, m)
        stats["F"] += 1
        # ratio E(N)_m / mu^m, tracked in floats for the report only
        r = lhs / rhs
        if r > stats["worstF"][0]:
            stats["worstF"] = (r, (P, w, D, m))
    mu = num / den
    for lam in LAMBDAS:
        lg = lam * amax + math.log(sum(v * math.exp(lam * (a - amax))
                                       for a, v in d.items()) / tot)
        gap = lg - mu * math.expm1(lam)
        stats["mgf"] += 1
        if gap > stats["worstG"][0]:
            stats["worstG"] = (gap, (P, w, D, lam))


def new_stats():
    return {"F": 0, "mgf": 0, "pts": 0,
            "worstF": (0.0, None), "worstG": (-math.inf, None)}


def report(name, s):
    print(f"{name}: points {s['pts']}, (F) checks {s['F']} (every 2 ≤ m ≤"
          f" max N, exact integers; m = 1 is the exact mean), 0 failures")
    r, at = s["worstF"]
    print(f"  max E[(N)_m]/mu^m over m ≥ 2: {r:.6f} at (P,w,Δ,m)={at}")
    g, at = s["worstG"]
    print(f"  max float log-gap log E e^(λN) - mu(e^λ-1): {g:.3e}"
          f" at (P,w,Δ,λ)={at}  [{s['mgf']} (point, λ) pairs]")


def main():
    t0 = time.time()
    print("DENSITY4_POISSON: factorial-moment bound E[(N)_m] <= mu^m")
    print(f"LAMBDAS (report only) = {LAMBDAS}")

    # G3: Δ = 1 is hypergeometric; also cross-check joint_trunc.
    n3 = 0
    for P in range(2, PMAX1 + 1):
        J = joint(P, 1)
        for w in range(1, P + 1):
            tot = math.comb(P, w)
            for a in range(w):
                hg = math.comb(w - 1, a) * math.comb(P - w + 1, w - a)
                assert J[w].get(a, 0) == hg, ("HG", P, w, a)
                n3 += 1
    print(f"G3: Δ=1 distribution == Hypergeometric(P, w-1, w) at all P ≤ "
          f"{PMAX1}, all w: {n3} probabilities, exact")
    nx = 0
    for P in range(2, 41):
        for D in range(1, P):
            J, T = joint(P, D), joint_trunc(P, D, WMAX2)
            for k in range(min(P, WMAX2) + 1):
                assert J[k] == T[k], ("trunc", P, D, k)
                nx += 1
    print(f"joint_trunc == density4_tail.joint on all P ≤ 40, k ≤ {WMAX2}:"
          f" {nx} rows")

    s1 = new_stats()
    for P in range(2, PMAX1 + 1):
        for D in range(1, P):
            J = joint(P, D)
            for w in range(2, P + 1):
                check_point(P, D, w, J[w], s1)
                s1["pts"] += 1
    report(f"G1 (all P ≤ {PMAX1})", s1)

    s2 = new_stats()
    for P in PS2:
        ds = deltas2(P)
        for D in ds:
            T = joint_trunc(P, D, WMAX2)
            for w in range(2, WMAX2 + 1):
                check_point(P, D, w, T[w], s2)
                s2["pts"] += 1
        print(f"  G2 P={P}: Δ in {ds}")
    report(f"G2 (P in {PS2}, w ≤ {WMAX2})", s2)
    print("RESULT: (F) holds at every point checked, hence the Poisson MGF"
          " bound holds there for every λ ≥ 0 (Lemma 1).")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"[time {time.time() - t0:.1f} s, peak RSS {rss / 1024:.1f} MB]",
          file=sys.stderr)


if __name__ == "__main__":
    main()
