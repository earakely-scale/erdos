"""Sumset family for Erdős #530 (other side): exact s(S) for S = A+A or A+B.
Usage: python3 sumsets.py OUT.jsonl [--timeout SEC] [--maxN N]
A sumset has no prescribed size, so each record compares s(S) with s([1,|S|]),
computed from optimal Golomb ruler lengths (OEIS A003022), i.e. at equal size.
Solver and witness check are those of run_families.py (exact search in sidon_max.c)."""
import json, math, random, sys
from run_families import solve
G = [0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151, 177, 199, 216, 246]  # optimal Golomb length G[m] (A003022), as in summarize.py
def interval_value(N): return max(m for m in range(1, len(G)) if G[m] <= N - 1)  # = s([1,N])

def sumset(A, B): return sorted({a + b for a in A for b in B})

def candidates(rng):
    # A+A for A a random k-subset of [0, c*k)
    for c in (1.5, 2, 4, 8):
        for k in range(4, 14):
            for r in range(2):
                A = rng.sample(range(int(c * k)), k)
                yield f"A+A_rand_c{c}_k{k}_#{r}", sumset(A, A)
    # A+B, A and B independent random k-subsets of [0, 2k)
    for k in range(4, 12):
        for r in range(2):
            A = rng.sample(range(2 * k), k); B = rng.sample(range(2 * k), k)
            yield f"A+B_rand_c2_k{k}_#{r}", sumset(A, B)
    # A+A for A = interval plus one far point (union of a long and a translated interval)
    for k in range(5, 40):
        A = list(range(k)) + [3 * k]
        yield f"A+A_interval_plus_point_k{k}", sumset(A, A)
    # A+A for A a Sidon set (|A+A| = k(k+1)/2): greedy Sidon (Mian-Chowla) prefix
    mc = [1]
    while len(mc) < 12:
        x = mc[-1] + 1
        while True:
            T = mc + [x]
            if len({a + b for i, a in enumerate(T) for b in T[i:]}) == len(T) * (len(T) + 1) // 2: break
            x += 1
        mc.append(x)
    for k in range(5, 12):
        yield f"A+A_mianchowla_k{k}", sumset(mc[:k], mc[:k])
    # sums of two squares i^2 + j^2, 0 <= i <= j < k
    for k in range(5, 12):
        Q = [i * i for i in range(k)]
        yield f"squares+squares_k{k}", sumset(Q, Q)

def main():
    out = sys.argv[1]; args = sys.argv[2:]
    timeout = float(args[args.index("--timeout") + 1]) if "--timeout" in args else 60.0
    maxN = int(args[args.index("--maxN") + 1]) if "--maxN" in args else 81
    rng = random.Random(530)
    with open(out, "a") as f:
        for name, S in candidates(rng):
            N = len(S)
            if N < 16 or N > maxN: continue
            s, W, dt = solve(S, timeout)
            iv = interval_value(N)
            rec = dict(N=N, family=name, s=s, interval=iv, deficit=None if s is None else s - iv,
                       ratio=None if s is None else s / math.sqrt(N), secs=round(dt, 2), set=S, witness=W)
            f.write(json.dumps(rec) + "\n"); f.flush()
            print(N, name, s, iv, None if s is None else s - iv, round(dt, 2), flush=True)

if __name__ == "__main__":
    main()
