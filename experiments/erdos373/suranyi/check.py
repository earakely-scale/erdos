"""Stdlib check for ErdosSwarm/Erdos373Suranyi.lean.

Usage: python3 -I experiments/erdos373/suranyi/check.py ErdosSwarm/Erdos373Suranyi.lean [NCOMP]

Reads the chunks `theorem chunk_i : chunk p top = true` and the case split in
`sol_le_10000` from the Lean file. Then:
1. checks there is no sorry, admit or native_decide outside comments;
2. checks that the chunks chain from p = 2 (each chunk starts at the previous top), that the last
   top is at least 10000, and that `sol_le_10000` sends each n to a chunk with p < n <= top;
3. re-runs each chunk with the module's semantics (`isPrimeTD` of p, `primesIn`, `walk` over
   consecutive primes, `checkN` and `scanB` with b carried, fuel included) and checks it returns
   true;
4. independently (no prime stop, no b-loop: residues of factorials mod 2^61 - 1 give every
   candidate b for each (n, a), and candidates are checked exactly with integers) computes the set
   {(n, a, b) | n! = a! b!, 1 < n <= 10000, 1 < a, 1 < b <= a, a + 1 != n} and checks it is
   {(10, 7, 6)}, the right-hand side of `erdos_373_suranyi_inter_le_10000` (a >= n is impossible
   since b! >= 2, so a <= n - 2);
5. with NCOMP > 10000, runs 3's chunk from 10007 to the first prime >= NCOMP (computation only,
   not Lean-checked).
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


def scan_b(n, p, fuel, a, q, b, fb):
    """scanB: advance b while b! < Q; then b! != Q unless (10, 7, 6); stop after a = p."""
    for _ in range(fuel):
        if fb < q:
            b, fb = b + 1, fb * (b + 1)
            continue
        if not (fb != q or (n == 10 and a == 7 and b == 6)):
            return False
        if a <= p:
            return True
        a, q = a - 1, q * a
    return False


def check_n(n, p):
    return True if n < p + 2 else scan_b(n, p, 2 * n, n - 2, n * (n - 1), 1, 1)


def walk(top, lst):
    if not lst:
        return False
    for p, p2 in zip(lst, lst[1:]):
        if not all(check_n(n, p) for n in range(p + 1, p + 1 + max(p2 - p, 0))):
            return False
    return top <= lst[-1]


def primes_in(lo, length):
    return [x for x in range(lo, lo + length) if is_prime_td(x)]


def chunk(p, top):
    return is_prime_td(p) and walk(top, [p] + primes_in(p + 1, max(top - p, 0)))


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
    chunks = [(int(p), int(top)) for p, top in
              re.findall(r"theorem chunk_\d+ : chunk (\d+) (\d+) = true := by decide \+kernel", code)]
    covered = sorted(chunks)
    nxt = 2
    for p, top in covered:
        if p != nxt:
            fail(f"[2] chunk starts at {p}, not at the previous top {nxt}")
        nxt = top
    if nxt < N:
        fail(f"[2] chunks end at {nxt}, below {N}")
    m = re.search(r"theorem sol_le_10000.*?(?=\ntheorem|\n/--)", code, flags=re.S)
    cuts = sorted(int(c) for c in re.findall(r"Nat\.lt_or_ge (\d+) n", m.group(0))) if m else []
    if cuts != [p for p, _ in covered][1:]:
        fail(f"[2] case split {cuts} does not match chunk starts {[p for p, _ in covered][1:]}")
    if len(chunks) == 4 and ok:
        print(f"[2] PASS chunks (p, top) {covered} chain from 2 to {nxt} >= {N}; case split {cuts}")
    # [3]
    bad = [(p, top) for p, top in chunks if not chunk(p, top)]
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
        top = ncomp
        while not is_prime_td(top):
            top += 1
        if chunk(10007, top):
            print(f"[5] computation only: chunk(10007, {top}) passes, so no solution for 10007 < n <= {top}")
        else:
            fail(f"[5] chunk(10007, {top}) fails")
    print("ALL PASS" if ok else "SOME CHECKS FAILED")
    if not ok:
        sys.exit(1)


main()
