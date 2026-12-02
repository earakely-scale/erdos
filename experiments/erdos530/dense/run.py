"""Run maxsidon on every instance; print a CSV row per instance.
Usage: python3 run.py SOLVER TIMEOUT_SECONDS < instances.txt > results.csv
Each solved row's optimal set is rechecked here (Sidon in Z_m and inside D).
'best' is exact (exhaustive branch and bound); a timeout is reported as such."""
import math, subprocess, sys

def is_sidon(S, m):
    ds = [(a - b) % m for a in S for b in S if a != b]
    return len(ds) == len(set(ds))

solver, tl = sys.argv[1], float(sys.argv[2])
print("family,m,size_D,delta,best,best/(delta*sqrt m),best/sqrt(delta*m),best/sqrt(m),nodes,set")
for line in sys.stdin:
    f = line.split()
    if not f:
        continue
    name, m, k = f[0], int(f[1]), int(f[2])
    D = list(map(int, f[3:]))
    delta = k / m
    try:
        out = subprocess.run([solver], input=" ".join(f[1:]) + "\n",
                             capture_output=True, text=True, timeout=tl).stdout.split()
    except subprocess.TimeoutExpired:
        print(f"{name},{m},{k},{delta:.4f},TIMEOUT,,,,,", flush=True)
        continue
    best, nodes, S = int(out[2]), out[3], list(map(int, out[4:]))
    assert len(S) == best and is_sidon(S, m) and set(S) <= set(D)
    print(f"{name},{m},{k},{delta:.4f},{best},{best/(delta*math.sqrt(m)):.3f},"
          f"{best/math.sqrt(delta*m):.3f},{best/math.sqrt(m):.3f},{nodes},"
          + " ".join(map(str, S)), flush=True)
