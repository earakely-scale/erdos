"""Stdlib check for ErdosSwarm/Erdos373Suranyi.lean.

Usage: python3 -I experiments/erdos373/suranyi/check.py ErdosSwarm/Erdos373Suranyi.lean [NCOMP]

Reads the chunks `theorem chunk_i : checkRange lo len = true` and the case split in
`sol_le_10000` from the Lean file. Then:
1. checks there is no sorry, admit or native_decide outside comments;
2. checks that the chunks cover 2..10000 with no gap, and that `sol_le_10000` sends each n to a
   chunk that covers it;
3. re-runs each chunk with the module's semantics (`scanDown` from a = n - 2 with Q = n!/a!,
   stopping at a < 2 or a + 1 prime by trial division; `bLoop` over b with b! <= Q, fuel
   included) and checks it returns true;
4. independently (no prime stop, no b-loop: residues of factorials mod 2^61 - 1 give every
   candidate b for each (n, a), and candidates are checked exactly with integers) computes the set
   {(n, a, b) | n! = a! b!, 1 < n <= 10000, 1 < a, 1 < b <= a, a + 1 != n} and checks it is
   {(10, 7, 6)}, the right-hand side of `erdos_373_suranyi_inter_le_10000` (a >= n is impossible
   since b! >= 2, so a <= n - 2);
5. with NCOMP > 10000, repeats 3's scan for n <= NCOMP (computation only, not Lean-checked).
Every check sets a flag; nothing relies on assert, so `python3 -O` checks the same.
"""
import math
import re
import sys

ok = True
N = 10000


def fail(msg):
    global ok
    ok = False
    print("FAILED:", msg)


def strip_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def is_prime_td(p):
    """isPrimeTD: 2 <= p and no d in range'(2, p) with d * d <= p and p % d == 0."""
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def b_loop(n, a, q, fuel, b, fb):
    for _ in range(fuel):
        if q < fb:
            return True
        if not (fb != q or (n == 10 and a == 7 and b == 6)):
            return False
        b, fb = b + 1, fb * (b + 1)
    return False


def scan_down(n, fuel, a, q):
    for _ in range(fuel):
        if a < 2:
            return True
        if is_prime_td(a + 1):
            return True
        if not b_loop(n, a, q, n + 2, 2, 2):
            return False
        a, q = a - 1, q * a
    return False


def check_range(lo, length):
    return all(scan_down(n, n, n - 2, n * (n - 1)) for n in range(lo, lo + length))


def main():
    if len(sys.argv) < 2:
        print("usage: check.py ErdosSwarm/Erdos373Suranyi.lean [NCOMP]")
        sys.exit(2)
    src = open(sys.argv[1], encoding="utf-8").read()
    code = strip_comments(src)
    # [1]
    if re.search(r"\b(sorry|admit|native_decide)\b", code):
        fail("[1] sorry/admit/native_decide in code")
    else:
        print("[1] PASS no sorry/admit/native_decide")
    # [2]
    chunks = [(int(lo), int(ln)) for lo, ln in
              re.findall(r"theorem chunk_\d+ : checkRange (\d+) (\d+) = true := by decide \+kernel",
                         code)]
    covered = sorted(chunks)
    nxt = 2
    for lo, ln in covered:
        if lo != nxt:
            fail(f"[2] gap or overlap at {nxt} (chunk starts {lo})")
        nxt = lo + ln
    if nxt != N + 1:
        fail(f"[2] chunks end at {nxt - 1}, not {N}")
    m = re.search(r"theorem sol_le_10000.*?(?=\ntheorem|\n/--)", code, flags=re.S)
    cuts = [int(c) for c in re.findall(r"Nat\.lt_or_ge n (\d+)", m.group(0))] if m else []
    los = [lo for lo, _ in covered]
    if cuts != los[1:]:
        fail(f"[2] case split {cuts} does not match chunk starts {los[1:]}")
    if len(chunks) == 4 and ok:
        print(f"[2] PASS chunks {covered} cover 2..{N}; case split {cuts}")
    # [3]
    bad = [(lo, ln) for lo, ln in chunks if not check_range(lo, ln)]
    if bad or not chunks:
        fail(f"[3] chunks fail under the module's semantics: {bad}")
    else:
        print("[3] PASS every chunk returns true with the module's semantics")
    # [4]
    # Independent of the Lean method (no prime stop, no b-loop). Residues mod the prime
    # P = 2^61 - 1 > N: n!/a! = b! forces F[n] * F[a]^-1 = F[b] (mod P), F[k] = k! mod P, so a
    # dictionary from residues to b finds every candidate; candidates are checked exactly with
    # integers. b <= a needs a!^2 >= n!; the loop over a stops once 2 log a! < log n! - 1
    # (math.lgamma, a margin far above its float error).
    P = 2 ** 61 - 1
    F = [1] * (N + 1)
    for k in range(1, N + 1):
        F[k] = F[k - 1] * k % P
    IF = [1] * (N + 1)
    IF[N] = pow(F[N], P - 2, P)
    for k in range(N, 0, -1):
        IF[k - 1] = IF[k] * k % P
    res = {}
    for b in range(2, N + 1):
        res.setdefault(F[b], []).append(b)
    lg = [math.lgamma(k + 1) for k in range(N + 1)]
    sols = set()
    cands = 0
    for n in range(2, N + 1):
        fn, half = F[n], lg[n] - 1.0
        for a in range(n - 2, 1, -1):
            if 2 * lg[a] < half:
                break
            for b in res.get(fn * IF[a] % P, ()):
                cands += 1
                if 1 < b <= a and math.prod(range(a + 1, n + 1)) == math.factorial(b):
                    sols.add((n, a, b))
    if sols != {(10, 7, 6)}:
        fail(f"[4] independent set {sorted(sols)} != {{(10, 7, 6)}}")
    if not re.search(r"theorem erdos_373_suranyi_inter_le_10000 :(?:(?!:=)[\s\S])*?\{x \| x\.1 ≤ 10000\} = "
                     r"\{\(10, 7, 6\)\} :=", code):
        fail("[4] erdos_373_suranyi_inter_le_10000 does not state ... ∩ {x | x.1 ≤ 10000} = {(10, 7, 6)}")
    if ok:
        print(f"[4] PASS independent recomputation (residues mod 2^61 - 1, {cands} candidates checked "
              "exactly): the set for n <= 10000 is {(10, 7, 6)}")
    # [5]
    if len(sys.argv) > 2:
        ncomp = int(sys.argv[2])
        if check_range(N + 1, ncomp - N):
            print(f"[5] computation only: scan passes for {N} < n <= {ncomp}")
        else:
            fail(f"[5] scan fails somewhere in {N} < n <= {ncomp}")
    print("ALL PASS" if ok else "SOME CHECKS FAILED")
    if not ok:
        sys.exit(1)


main()
