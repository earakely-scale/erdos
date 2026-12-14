"""Independent check for ErdosSwarm/Erdos414Small.lean (Erdős #414 for m, n ≤ 10000).

Standard library only. Usage:
    python3 -I experiments/erdos414/small/check.py ErdosSwarm/Erdos414Small.lean [--bound B]

h(n) = n + τ(n), τ computed here by a divisor sieve (not by the Lean file's trial division).
1. T (the `Reaches` target in the Lean file) lies on the h-orbit of 1.
2. Direct iteration: every n in [1, N] reaches T (h is increasing along an orbit, so iterate
   while v < T and require v == T at the end).
3. The chunk theorems cover [1, T) without gaps: chunk j sweeps [lo_j, lo_j + c_j), the first
   ends at T, each ends where the previous starts, and the last starts at 1. W0 = [T].
4. Each window W_j is the ascending list of the values in [lo_j, lo_j + len) that reach T.
5. Replays every `sw` sweep exactly as the Lean definition runs it, and checks it returns true
   (this is what each `decide +kernel` evaluates).
6. Computation only, not Lean-checked: for every n ≤ B (default 100000), the least value on the
   orbit of 1 that the orbit of n reaches, and the largest such value over n ≤ B.
"""
import re
import sys


def tau_sieve(x):
    tau = [0] * (x + 1)
    for d in range(1, x + 1):
        for m in range(d, x + 1, d):
            tau[m] += 1
    return tau


def main():
    path = sys.argv[1]
    bound = 100000
    if "--bound" in sys.argv:
        bound = int(sys.argv[sys.argv.index("--bound") + 1])
    src = open(path, encoding="utf-8").read()
    ok = True

    def report(cond, msg):
        nonlocal ok
        print(("PASS " if cond else "FAIL ") + msg)
        ok = ok and cond

    T = int(re.search(r"def Reaches \(n : ℕ\) : Prop := ∃ i, h\^\[i\] n = (\d+)", src).group(1))
    N = int(re.search(r"theorem erdos_414_le_(\d+) :", src).group(1))
    W = {int(j): [int(x) for x in body.split(",")]
         for j, body in re.findall(r"def W(\d+) : List ℕ := \[([^\]]*)\]", src)}
    chunks = [(int(j), int(n), int(lo), int(wj), int(c), int(wp))
              for j, n, lo, wj, c, wp in re.findall(
                  r"theorem chunk(\d+) \(hW : ∀ g ∈ W\d+, Reaches g\) :\n.*\n"
                  r"  sw_sound (\d+) (\d+) W(\d+) (\d+) W(\d+) hW \(by decide \+kernel\)", src)]
    print(f"N = {N}, T = {T}, {len(chunks)} chunks, windows W0..W{max(W)}")

    X = 2 * max(T, bound) + 2000
    tau = tau_sieve(X)
    h = lambda n: n + tau[n]

    orbit1, v = [], 1
    while v <= X - 200:
        orbit1.append(v)
        v = h(v)
    report(T in orbit1, f"1: T = {T} is on the orbit of 1 (index {orbit1.index(T) if T in orbit1 else '-'})")

    def reaches(n, target):
        while n < target:
            n = h(n)
        return n == target

    bad = [n for n in range(1, N + 1) if not reaches(n, T)]
    report(not bad, f"2: every n in [1, {N}] reaches {T} by direct iteration" + (f" (fails: {bad[:5]})" if bad else ""))

    chunks.sort()
    cover = [j for j, *_ in chunks] == list(range(1, len(chunks) + 1)) and W.get(0) == [T]
    hi = T
    for j, n, lo, wj, c, wp in chunks:
        cover = cover and n == N and wj == j and wp == j - 1 and lo + c == hi
        hi = lo
    cover = cover and hi == 1
    report(cover, f"3: chunks cover [1, {T}) contiguously, W0 = [{T}], every chunk uses N = {N}")

    good = {g for g in range(1, T + 1) if reaches(g, T)}
    win_ok = True
    for j, n, lo, wj, c, wp in chunks:
        Wj = W[j]
        span = range(lo, Wj[-1] + 1) if Wj else range(0)
        win_ok = win_ok and Wj == sorted(Wj) and Wj == [x for x in span if x in good] and Wj[0] >= lo
    report(win_ok, "4: each window W_j lists, ascending, exactly the values reaching T in its range")

    def mem_s(x, G):
        for g in G:
            if g < x:
                continue
            return g == x
        return False

    def sw(n_, lo, Wj, c, G):
        for cc in range(c - 1, -1, -1):
            v = lo + cc
            if mem_s(h(v), G):
                G = [v] + G
            elif v <= n_:
                return False
        return all(mem_s(w, G) for w in Wj)

    sw_ok = all(sw(n, lo, W[wj], c, W[wp]) for j, n, lo, wj, c, wp in chunks)
    report(sw_ok, f"5: every sw sweep (as defined in the Lean file) returns true")
    print(f"   max τ(v) for v < T: {max(tau[1:T])}")

    on1 = set(orbit1)
    meet = []
    for n in range(1, bound + 1):
        m = n
        while m not in on1:
            m = h(m)
        meet.append(m)
    worst = max(meet)
    print(f"6 [computation only]: every n ≤ {bound} meets the orbit of 1; the largest first meeting "
          f"value is {worst} (n = {meet.index(worst) + 1})")
    print("ALL PASS" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
