"""Stdlib check for ErdosSwarm/Erdos694Small.lean.

Usage: python3 -I experiments/erdos694/small/check.py ErdosSwarm/Erdos694Small.lean

Reads X and B from `cert_ok : certOK X B cert` and the list `cert` from the Lean file. Then, with
separate code (φ from the prime factorisation, primes by trial division):
1. recomputes bound X = X * ∏ p // ∏ (p - 1) over the primes p ≤ X + 1 and compares it with B;
2. re-checks certOK: every m ≤ B with 0 < φ(m) ≤ X has cert[m] ≠ m and φ(cert[m]) = φ(m);
3. independently counts, for each 1 ≤ n ≤ X, the m ≤ B with φ(m) = n, and checks that no n has
   exactly one (a sieve, not the certificate).
Every check sets a flag; nothing relies on assert, so `python3 -O` checks the same.
"""
import re
import sys


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def phi(n):
    if n == 0:
        return 0
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def main():
    ok = True
    src = open(sys.argv[1], encoding="utf-8").read()
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(r"\b%s\b" % bad, code):
            print("FAIL: found", bad)
            ok = False
    m = re.search(r"theorem cert_ok : certOK (\d+) (\d+) cert = true := by decide \+kernel", src)
    if not m:
        print("FAIL: cert_ok not found")
        return False
    X, B = int(m.group(1)), int(m.group(2))
    if not re.search(r"theorem bound_%d : bound %d = %d := by decide \+kernel" % (X, X, B), src):
        print("FAIL: bound lemma not found")
        ok = False
    body = re.search(r"def cert : List ℕ := \[(.*?)\]", src, flags=re.S).group(1)
    cert = [int(x) for x in body.replace("\n", "").split(",")]
    # 1. the preimage bound
    num = den = 1
    for p in range(2, X + 2):
        if is_prime(p):
            num *= p
            den *= p - 1
    if X * num // den != B:
        print("FAIL: bound", X * num // den, "!=", B)
        ok = False
    # 2. the certificate (getD m 0: entries past the end read as 0)
    checked = 0
    for mm in range(B + 1):
        v = phi(mm)
        if 0 < v <= X:
            c = cert[mm] if mm < len(cert) else 0
            checked += 1
            if c == mm or phi(c) != v:
                print("FAIL: cert entry", mm, c)
                ok = False
    # 3. an independent count of preimages ≤ B
    ph = list(range(B + 1))
    for p in range(2, B + 1):
        if ph[p] == p:
            for k in range(p, B + 1, p):
                ph[k] -= ph[k] // p
    cnt = [0] * (X + 1)
    for mm in range(1, B + 1):
        if ph[mm] != phi(mm):
            print("FAIL: sieve and factorisation disagree at", mm)
            ok = False
        if ph[mm] <= X:
            cnt[ph[mm]] += 1
    unique = [n for n in range(1, X + 1) if cnt[n] == 1]
    if unique:
        print("FAIL: unique preimage for", unique)
        ok = False
    attained = sum(1 for n in range(1, X + 1) if cnt[n])
    # README: the largest actual preimage of a value <= 100 is 420 (phi 420 = 96).
    largest = max(mm for mm in range(1, B + 1) if ph[mm] <= X)
    if X == 100 and largest != 420:
        print("FAIL: largest preimage", largest, "!= 420")
        ok = False
    print("X =", X, "B =", B, "m with 0 < phi(m) <= X:", checked,
          "values attained:", attained, "max multiplicity:", max(cnt[1:]),
          "largest preimage:", largest)
    return ok


if __name__ == "__main__":
    if main():
        print("ALL PASS")
    else:
        print("SOME CHECK FAILED")
        sys.exit(1)
