"""Monte Carlo (seeded, stdlib only) of the fibre statistics behind NOTES.md
section 4: for m = floor(3n/4), estimate per n
  gain   = E Gamma = E sum_s C(N_s - 1, 2) 1{N_s >= 1}   (excess over the pair baseline)
  F3     = E #{s : N_s >= 3}
  S_K    = E sum_s C(N_s,3) 1{3 <= N_s <= K}, K = 6
  W_K    = E sum_s C(N_s,3) 1{N_s > K}
  T3, T4 = E sum_s C(N_s,3), E sum_s C(N_s,4)
Usage: python3 clusters.py [n] [draws] > clusters.log"""
import random, sys
from math import comb, isqrt

def families(n, rng):
    yield "interval", list(range(1, n + 1))
    X = int(n ** 1.5); yield "random[n^1.5]", sorted(rng.sample(range(1, X + 1), n))
    X = n * n; yield "random[n^2]", sorted(rng.sample(range(1, X + 1), n))
    X = n ** 3; yield "random[n^3]", sorted(rng.sample(range(1, X + 1), n))
    L = isqrt(n); yield "2D-GAP", [i + 10 * n * j for i in range(L) for j in range(n // L)][:n]
    yield "blocks(5)", [i + n ** 3 * j for j in range(n // 5) for i in range(5)][:n]
    yield "squares", [i * i for i in range(1, n + 1)]

def run(A, m, draws, rng, K=6):
    acc = dict(gain=0, F3=0, S=0, W=0, T3=0, T4=0)
    for _ in range(draws):
        th, et = rng.random(), rng.random()
        cnt = {}
        for a in A:
            x = (a * m * th + et)
            if x % 1.0 < 0.5:
                s = int(x // 1) % m
                cnt[s] = cnt.get(s, 0) + 1
        for k in cnt.values():
            acc["gain"] += comb(k - 1, 2)
            if k >= 3:
                acc["F3"] += 1
                c3 = comb(k, 3)
                acc["T3"] += c3; acc["T4"] += comb(k, 4)
                if k <= K: acc["S"] += c3
                else: acc["W"] += c3
    return {k: v / draws / len(A) for k, v in acc.items()}

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 240
    draws = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    m = 3 * n // 4
    rng = random.Random(530)
    print(f"n={n} m={m} draws={draws}; all values divided by n")
    print(f"generic references: T3 ~ 1/27={1/27:.4f}, universal T3 >= {comb(n,3)/(16*m*m)/n:.4f}, T4 ~ {comb(n,4)/(16*m**3)/n:.4f}")
    print("family          gain     F3     S_6     W_6      T3       T4")
    for name, A in families(n, rng):
        r = run(A, m, draws, random.Random(sum(map(ord, name))))
        print(f"{name:14s} {r['gain']:7.4f} {r['F3']:7.4f} {r['S']:7.4f} {r['W']:7.4f} {r['T3']:8.4f} {r['T4']:8.4f}")
