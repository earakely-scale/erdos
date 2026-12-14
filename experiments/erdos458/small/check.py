"""Independent check for ErdosSwarm/Erdos458Small.lean (Erdős #458 for k ≤ 166).

Standard library only. Usage:
    python3 -I experiments/erdos458/small/check.py ErdosSwarm/Erdos458Small.lean [--bound N]

1. The literal list `ps` in the Lean file equals the primes below 1000 (sieve).
2. For every pair of consecutive primes p < q < 1000, lcm(1..q-1) < p * lcm(1..p).
   These are the k = 0..166 cases of FC erdos_458 (p_0 = 2, p_167 = 997).
3. Computation only, not Lean-checked: the same inequality for all consecutive primes
   below --bound (default 1000000), using the ratio lcm(1..q-1)/lcm(1..p), which is the
   product of the primes r with some power r^a (a >= 2) in (p, q).
"""
import math
import re
import sys


def sieve(n):
    s = bytearray([1]) * n
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n) if s[i]]


def main():
    path = sys.argv[1]
    bound = 1000000
    if "--bound" in sys.argv:
        bound = int(sys.argv[sys.argv.index("--bound") + 1])
    src = open(path, encoding="utf-8").read()
    m = re.search(r"def ps : List ℕ :=\s*\[([^\]]*)\]", src)
    ps = [int(x) for x in m.group(1).replace("\n", " ").split(",")]
    ok = True
    if ps == sieve(1000):
        print(f"PASS list ps: the {len(ps)} primes below 1000, last {ps[-1]}")
    else:
        print("FAIL list ps")
        ok = False

    # 2. exact lcm check, k = 0..166
    L = [1]
    for n in range(1, 1000):
        L.append(math.lcm(L[-1], n))
    bad = [(p, q) for p, q in zip(ps, ps[1:]) if not L[q - 1] < p * L[p]]
    if not bad and len(ps) - 1 == 167:
        print("PASS lcm(1..q-1) < p*lcm(1..p) for all 167 consecutive pairs below 1000 (k = 0..166)")
    else:
        print("FAIL pairs", bad[:5])
        ok = False

    # 3. ratio form up to the bound (computation only)
    pr = sieve(bound)
    prset = set(pr)
    worst = 0.0
    worst_pair = None
    for p, q in zip(pr, pr[1:]):
        ratio = 1
        for r in pr:
            if r * r >= q:
                break
            x = r * r
            while x < q:
                if x > p:
                    ratio *= r
                    break
                x *= r
        if not ratio < p:
            print("FAIL ratio at", p, q)
            ok = False
        if ratio / p > worst:
            worst, worst_pair = ratio / p, (p, q)
    print(f"PASS (computation) ratio < p for all {len(pr) - 1} consecutive pairs below {bound}; "
          f"max ratio/p = {worst:.4f} at {worst_pair}")
    print("ALL PASS" if ok else "SOME FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
