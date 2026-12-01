"""Exact largest Sidon subset s(A) of structured N-sets A (Erdős #530, the other side).
Usage: python3 run_families.py OUT.jsonl N1 N2 ... [--timeout SEC]
Every set is a set of integers; {a+b*alpha} is replaced by the Freiman-2-isomorphic
{a+b*M} with M = 2P (so a+b*M sums are distinct exactly when (a,b) sums are).
Each witness returned by sidon_max is re-checked here (all pairwise sums distinct);
maximality rests on the exhaustive search in sidon_max.c."""
import json, math, random, subprocess, sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "sidon_max")

def solve(A, timeout):
    inp = f"{len(A)}\n" + " ".join(map(str, sorted(A))) + "\n"
    t0 = time.time()
    try:
        out = subprocess.run([BIN], input=inp, capture_output=True, text=True, timeout=timeout).stdout.split("\n")
    except subprocess.TimeoutExpired:
        return None, None, time.time() - t0
    s, nodes = map(int, out[0].split())
    W = list(map(int, out[1].split()))
    assert len(W) == s and set(W) <= set(A)
    sums = [W[i] + W[j] for i in range(s) for j in range(i, s)]
    assert len(sums) == len(set(sums)), "witness not Sidon"
    return s, W, time.time() - t0

def families(N, rng):
    h = N // 2
    yield "interval", list(range(1, N + 1))
    for gap in (h // 2, h, 2 * N, 10 * N):   # [1,h] U [h+gap+1, ...]
        yield f"two_intervals_gap{gap}", list(range(1, h + 1)) + list(range(h + gap + 1, h + gap + 1 + N - h))
    third = N // 3
    yield "three_intervals_gap_len", [x for j in range(3) for x in range(1 + 2 * j * third, 1 + 2 * j * third + (third if j < 2 else N - 2 * third))]
    # AP of difference 1 followed by an AP of difference 2
    yield "AP1_then_AP2", list(range(1, h + 1)) + [h + 2 * i for i in range(1, N - h + 1)]
    # the first N elements of {0,2,4,...} U {0,3,6,...}
    yield "AP2_U_AP3", _ap_union(N)
    P = int(round(math.sqrt(N)))
    while N % P: P -= 1
    Q = N // P
    yield f"grid_{P}x{Q}", [a + b * 2 * P for a in range(P) for b in range(Q)]
    if N % 2 == 0: yield f"grid_2x{N//2}", [a + b * 4 for a in range(2) for b in range(N // 2)]
    yield "squares", [i * i for i in range(1, N + 1)]
    for c in (1.25, 1.5, 2, 4):
        for r in range(3):
            yield f"random_density{1/c:.2f}_#{r}", sorted(rng.sample(range(1, int(c * N) + 1), N))

def _ap_union(N):
    # {0,2,4,...} U {0,3,6,...} truncated to N elements in [0, X]: greedy smallest X
    X = 0
    while True:
        S = sorted(set(range(0, X + 1, 2)) | set(range(0, X + 1, 3)))
        if len(S) >= N: return S[:N]
        X += 1

def main():
    out = sys.argv[1]
    args = sys.argv[2:]
    timeout = 60.0
    if "--timeout" in args:
        i = args.index("--timeout"); timeout = float(args[i + 1]); args = args[:i] + args[i + 2:]
    rng = random.Random(530)
    with open(out, "a") as f:
        for N in map(int, args):
            for name, A in families(N, rng):
                assert len(A) == N == len(set(A)), name
                s, W, dt = solve(A, timeout)
                rec = dict(N=N, family=name, s=s, ratio=None if s is None else s / math.sqrt(N), secs=round(dt, 2), witness=W)
                f.write(json.dumps(rec) + "\n"); f.flush()
                print(N, name, s, None if s is None else round(s / math.sqrt(N), 4), round(dt, 2), flush=True)

if __name__ == "__main__":
    main()
