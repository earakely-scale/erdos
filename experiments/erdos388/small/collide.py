"""Equal products of two disjoint blocks of at least 4 consecutive integers (Erdős #388).

Usage: python3 -I experiments/erdos388/small/collide.py E

Lists every product (m + 1)(m + 2)...(m + k) with k >= 4, m >= 0 and value <= 10^E, and prints
each pair of such blocks with equal products where the lower block ends at or below the start of
the upper one (m1 + k1 <= m2, as in FC `erdos_388`). Computation only, not Lean-checked.
Stdlib only; no assert is used, so `python3 -O` behaves the same.
"""
import argparse


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("e", type=int, help="search values up to 10^E")
    a = ap.parse_args()
    if not 1 <= a.e <= 40:
        ap.error("E must be in 1..40")
    bound = 10 ** a.e
    seen = {}
    hits = []
    k = 4
    while True:
        p = 1
        for i in range(1, k + 1):
            p *= i
        if p > bound:
            break
        m = 0
        while p <= bound:
            for (m0, k0) in seen.get(p, ()):
                lo, hi = sorted([(m0, k0), (m, k)])
                if lo[0] + lo[1] <= hi[0]:
                    hits.append((lo, hi, p))
            seen.setdefault(p, []).append((m, k))
            p = p * (m + k + 1) // (m + 1)
            m += 1
        k += 1
    print(f"values <= 10^{a.e}: {len(seen)} distinct products, {len(hits)} disjoint equal pairs")
    for lo, hi, p in hits:
        print(f"(m1, k1) = {lo}, (m2, k2) = {hi}, product {p}")


if __name__ == "__main__":
    main()
