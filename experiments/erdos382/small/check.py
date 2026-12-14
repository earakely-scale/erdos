"""Independent check for ErdosSwarm/Erdos382Small.lean (Erdős #382 parts.ii for k ≤ 7 and k ≤ 8).

Standard library only. Usage:
    python3 -I experiments/erdos382/small/check.py ErdosSwarm/Erdos382Small.lean [--bound N]

1. Reads every pair (u, v) from `largestPrimeRepeated_<u> : LargestPrimeRepeated u v` in the
   Lean file and checks that `erdos_382_parts_ii_le_<v - u>` uses that pair. It factors each
   of u..v by trial division and checks FC's LargestPrimeRepeated u v: 1 ≤ u ≤ v, 2 ≤ v, and
   the largest prime p of the product has exponent ≥ 2 in it. The pairs must have
   v - u = 7 (u = 4541154) and v - u = 8 (u = 75047565).
2. Computation only, not Lean-checked: a pure-Python largest-prime-factor sieve up to --bound
   (default 5000000) finds, for each m with p² | m where p = P(m), the longest window [u, v]
   around m whose members all have largest prime factor ≤ p, and prints the best v - u.
   (search.py does the same with numpy up to 6·10⁷, and win.c in C up to 10¹⁰.)
"""
import argparse
import re
import sys


def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def largest_prime_repeated(u, v):
    if not (1 <= u <= v and 2 <= v):
        return False, None
    tot = {}
    for m in range(u, v + 1):
        for p, e in factor(m).items():
            tot[p] = tot.get(p, 0) + e
    p = max(tot)
    return tot[p] >= 2, p


def best_up_to(n):
    lp = [0] * (n + 1)
    for i in range(2, n + 1):
        if lp[i] == 0:
            for j in range(i, n + 1, i):
                lp[j] = i
    best = (-1, None)
    for m in range(4, n + 1):
        p = lp[m]
        if m % (p * p):
            continue
        u = m
        while u - 1 >= 2 and lp[u - 1] <= p:
            u -= 1
        v = m
        while v + 1 <= n and lp[v + 1] <= p:
            v += 1
        if v - u > best[0]:
            best = (v - u, (u, v, m, p))
    return best


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_file")
    ap.add_argument("--bound", type=int, default=5000000)
    a = ap.parse_args()
    if a.bound < 4:
        ap.error("--bound must be at least 4")
    src = open(a.lean_file, encoding="utf-8").read()
    pairs = [(int(x), int(y)) for t, x, y in
             re.findall(r"theorem largestPrimeRepeated_(\d+) : LargestPrimeRepeated (\d+) (\d+)", src)
             if t == x]
    ok = True
    if sorted(pairs) != [(4541154, 4541161), (75047565, 75047573)]:
        print(f"FAIL: expected the witness pairs (4541154, 4541161) and (75047565, 75047573), got {pairs}")
        ok = False
    for u, v in sorted(pairs):
        k = v - u
        use = f"theorem erdos_382_parts_ii_le_{k} :\n    ∀ k : ℕ, k ≤ {k} → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=\n  fun _ hk => ⟨{u}, {v}, largestPrimeRepeated_{u}, by omega⟩"
        if use not in src:
            print(f"FAIL: erdos_382_parts_ii_le_{k} does not use the pair ({u}, {v})")
            ok = False
        holds, p = largest_prime_repeated(u, v)
        for n in range(u, v + 1):
            f = factor(n)
            print(f"  {n} = " + " * ".join(f"{q}^{e}" if e > 1 else str(q) for q, e in sorted(f.items())))
        if holds:
            print(f"PASS LargestPrimeRepeated {u} {v}: largest prime {p}, exponent >= 2; v - u = {k}")
        else:
            print(f"FAIL LargestPrimeRepeated {u} {v} (holds={holds}, v-u={k})")
            ok = False
    gap, wit = best_up_to(a.bound)
    print(f"(computation only) best v - u with v <= {a.bound}: {gap} at (u, v, m, p) = {wit}")
    print("ALL PASS" if ok else "SOME FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
