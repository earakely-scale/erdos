"""Stdlib check for ErdosSwarm/Erdos647Small.lean.

Usage: python3 -I experiments/erdos647/small/check.py ErdosSwarm/Erdos647Small.lean [NCOMP]

Reads P, the chunks `theorem chunk_i : scan lo f n0 0 = true`, the case split in `witness` and the
bound N of `erdos_647_le_N` from the Lean file. Then:
1. checks there is no sorry, admit or native_decide outside comments, and that the primes in P are
   prime (trial division);
2. checks that the chunks cover 25..N with no gap, and that `witness` sends each k to a chunk
   that covers it;
3. re-runs each chunk's `scan` with the module's own semantics (`vp` with fuel 20, `dl`, running
   maximum) and checks it returns true;
4. independently (τ from a sieve, not from `dl`) checks max_{m<n} (m + τ(m)) ≥ n + 3 for every
   25 ≤ n ≤ N, that `dl P m ≤ τ(m)` for every m ≤ N, and that n = 24 gives exactly 26 (FC
   `erdos_647.variants.twenty_four`);
5. with NCOMP > N, repeats the sieve check of 4 up to NCOMP (computation only, not Lean-checked).
Every check sets a flag; nothing relies on assert, so `python3 -O` checks the same.
"""
import re
import sys


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def vp(p, f, m):
    v = 0
    while f > 0 and m % p == 0:
        m //= p
        v += 1
        f -= 1
    return v


def dl(ps, m):
    """The module's `dl`: Bool.rec 0 x c is `x if c else 0`, Bool.rec 1 2 c is `2 if c else 1`."""
    r = 1
    for p in ps:
        v = vp(p, 20, m)
        q = p ** v
        if not (m % q == 0 and (m // q) % p != 0):
            return 0
        r *= v + 1
        m //= q
    return r * (2 if 1 < m else 1)


def scan(ps, lo, f, n, cur):
    for _ in range(f):
        c = max(cur, (n - 1) + dl(ps, n - 1))
        if not (n < lo or n + 3 <= c):
            return False
        cur = c
        n += 1
    return True


def tau_sieve(n):
    """τ(m) for 0 <= m <= n from a smallest-prime-factor sieve (τ(0) is set to 0)."""
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    tau = [0] * (n + 1)
    if n >= 1:
        tau[1] = 1
    for m in range(2, n + 1):
        p = spf[m]
        k, e = m, 0
        while k % p == 0:
            k //= p
            e += 1
        tau[m] = tau[k] * (e + 1)
    return tau


def sieve_check(tau, n_hi):
    """First 25 <= n <= n_hi with max_{m<n} (m + τ(m)) < n + 3, or None; and the value at n = 24."""
    best, at24 = 0, None
    for n in range(1, n_hi + 1):
        best = max(best, (n - 1) + tau[n - 1])
        if n == 24:
            at24 = best
        if n >= 25 and best < n + 3:
            return n, at24
    return None, at24


def main():
    ok = True
    src = open(sys.argv[1], encoding="utf-8").read()
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = re.sub(r"--.*", "", code)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(r"\b%s\b" % bad, code):
            print("FAIL: found", bad)
            ok = False
    ps = [int(x) for x in re.search(r"def P : List ℕ := \[([0-9, ]*)\]", src).group(1).split(",")]
    if not all(is_prime(p) for p in ps):
        print("FAIL: P has a non-prime")
        ok = False
    m = re.search(r"theorem erdos_647_le_(\d+) : ¬ ∃ n > 24, n ≤ (\d+) ∧", src)
    N = int(m.group(1))
    if int(m.group(2)) != N:
        print("FAIL: theorem name and bound differ")
        ok = False
    chunks = [tuple(int(x) for x in c) for c in re.findall(
        r"theorem chunk_(\d+) : scan (\d+) (\d+) (\d+) 0 = true := by decide \+kernel", src)]
    if [c[0] for c in chunks] != list(range(len(chunks))):
        print("FAIL: chunks not numbered 0..k")
        ok = False
    # 2. coverage: chunk i proves k for max(lo, n0) <= k < n0 + f (and needs n0 >= 2)
    nxt = 25
    for i, lo, f, n0 in chunks:
        if n0 < 2 or max(lo, n0) > nxt:
            print("FAIL: gap before chunk", i)
            ok = False
        nxt = max(nxt, n0 + f)
    if nxt <= N:
        print("FAIL: chunks stop at", nxt - 1, "< N =", N)
        ok = False
    wit = src.split("theorem witness")[1].split("theorem erdos_647_le")[0]
    if ("k ≤ %d" % N) not in wit:
        print("FAIL: witness bound is not N")
        ok = False
    cuts = [int(x) for x in re.findall(r"rcases Nat.lt_or_ge k (\d+) with h \| h", wit)]
    used = [int(x) for x in re.findall(r"exact of_chunk chunk_(\d+) ", wit)]
    if used != list(range(len(chunks))) or len(cuts) != len(chunks) - 1:
        print("FAIL: witness case split does not use the chunks in order")
        ok = False
    else:
        lows = [25] + cuts
        highs = [c - 1 for c in cuts] + [N]
        for (i, lo, f, n0), a, b in zip(chunks, lows, highs):
            if not (max(lo, n0) <= a and b < n0 + f):
                print("FAIL: case", i, "range", a, b, "not inside chunk", i)
                ok = False
    # 3. the chunks' scans, with the module's semantics
    for i, lo, f, n0 in chunks:
        if not scan(ps, lo, f, n0, 0):
            print("FAIL: chunk", i, "scan is false")
            ok = False
    # 4. independent sieve check up to N, and dl <= τ
    tau = tau_sieve(N)
    bad, at24 = sieve_check(tau, N)
    if bad is not None:
        print("FAIL: n =", bad, "has max_{m<n} (m + τ(m)) <= n + 2")
        ok = False
    if at24 != 26:
        print("FAIL: n = 24 gives", at24, "not 26")
        ok = False
    for x in range(1, N + 1):
        if dl(ps, x) > tau[x]:
            print("FAIL: dl > τ at", x)
            ok = False
            break
    print("checked N = %d, %d chunks, P = %s (coverage, scans, sieve to N, dl <= τ, n = 24)"
          % (N, len(chunks), ps))
    # 5. computation only
    if len(sys.argv) > 2:
        nc = int(sys.argv[2])
        bad, _ = sieve_check(tau_sieve(nc), nc)
        if bad is not None:
            print("computation: n =", bad, "IS a witness (max_{m<n} (m + τ(m)) <= n + 2)")
            ok = False
        else:
            print("computation only: no n with 24 < n <= %d" % nc)
    return ok


if __name__ == "__main__":
    good = main()
    print("ALL PASS" if good else "FAILED")
    sys.exit(0 if good else 1)
