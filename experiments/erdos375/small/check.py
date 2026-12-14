#!/usr/bin/env python3
"""Offline cross-check for ErdosSwarm/Erdos375Check.lean (Erdos #375, Grimm, n <= 100000).

Usage: python3 -I experiments/erdos375/small/check.py ErdosSwarm/Erdos375Check.lean

Stdlib only. Every check records a flag (no bare asserts), so -O checks the same.
1. pd is exactly the primes below 1024, sp exactly the primes below 128, pd is increasing.
2. Re-runs the Lean scan (np, isP, cof, dflt, exc lookup, okm) from q = 1 to 100001 and from
   q = 49999 (prime) as in Erdos375ScanLo/Hi, and checks it passes.
3. Independently, for every prime gap (p, p') with p <= 100001, finds distinct primes for all
   numbers strictly between by bipartite matching (Grimm for the whole gap).
4. Every exception in exc is used: removing any one entry makes the scan fail.
"""
import re
import sys

FAIL = []


def flag(ok, msg):
    if not ok:
        FAIL.append(msg)
        print("FAIL:", msg)


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return s


def parse_list(src, name):
    m = re.search(r"def " + name + r" : List [^=]*:=\s*\[(.*?)\]", src, re.S)
    return m.group(1)


def main():
    src = open(sys.argv[1]).read()
    pd = [int(x) for x in re.findall(r"\d+", parse_list(src, "pd"))]
    sp = [int(x) for x in re.findall(r"\d+", parse_list(src, "sp"))]
    exc = [(int(a), int(b)) for a, b in
           re.findall(r"\((\d+), (\d+)\)", parse_list(src, "exc"))]
    S = sieve(200000)
    flag(pd == [p for p in range(1024) if S[p]], "pd is the primes below 1024")
    flag(sp == [p for p in range(128) if S[p]], "sp is the primes below 128")
    flag(all(a < b for a, b in zip(pd, pd[1:])), "pd increasing")
    print("pd", len(pd), "sp", len(sp), "exc", len(exc))

    def isP(n):
        if not (2 <= n < 1048576):
            return False
        for d in pd:
            if n < d * d:
                return True
            if n % d == 0:
                return False
        return True

    def np_(m, k):
        for _ in range(k):
            if isP(m):
                return m
            m += 1
        return m

    def fl(L):
        return [p for p in sp if p < L]

    def cof(l, m):
        for p in l:
            while m % p == 0 and m > 0:
                m //= p
        return m

    def wit(m, L, ex):
        d = 0
        for p in fl(L):
            if m % p == 0:
                d = p
        return ex.get(m, d)

    def okm(q, L, m, ex):
        l = fl(L)
        if cof(l, m) != 1:
            return True
        w = wit(m, L, ex)
        if not (w < L and w in sp and m % w == 0):
            return False
        for m2 in range(m + 1, q + L):
            if cof(l, m2) == 1 and wit(m2, L, ex) == w:
                return False
        return True

    def wchk(q, L, ex):
        return L <= 128 and all(okm(q, L, m, ex) for m in range(q + 1, q + L))

    def scan(T, k, q, ex):
        # first-match exception lookup, as `look`
        for _ in range(k):
            if T <= q:
                return True
            q2 = np_(q + 1, 128)
            if not (isP(q2) and q < q2 and wchk(q, q2 - q, ex)):
                return False
            q = q2
        return False

    exd = {}
    for a, b in exc:
        exd.setdefault(a, b)
    flag(S[49999] == 1, "49999 is prime")
    flag(scan(49999, 49999, 1, exd), "scan_lo passes")
    flag(scan(100001, 50002, 49999, exd), "scan_hi passes")
    flag(scan(100001, 100001, 1, exd), "single scan 1..100001 passes")

    # 3. independent Grimm check by matching over every gap
    primes = [p for p in range(2, 100200) if S[p]]
    spf = list(range(100200))
    for r in primes:
        if r * r >= 100200:
            break
        for j in range(r * r, 100200, r):
            if spf[j] == j:
                spf[j] = r

    def pfs(m):
        out = []
        while m > 1:
            r = spf[m]
            out.append(r)
            while m % r == 0:
                m //= r
        return out
    bad = 0
    for p, p2 in zip(primes, primes[1:]):
        if p > 100001:
            break
        ms = list(range(p + 1, p2))
        opts = {m: pfs(m) for m in ms}
        match = {}

        def aug(m, seen):
            for r in opts[m]:
                if r in seen:
                    continue
                seen.add(r)
                if r not in match or aug(match[r], seen):
                    match[r] = m
                    return True
            return False
        for m in ms:
            if not aug(m, set()):
                bad += 1
    flag(bad == 0, "independent matching finds distinct primes in every gap below 100001")

    # 4. every exception is needed
    for a, b in exc:
        ex2 = dict(exd)
        del ex2[a]
        q = max(p for p in primes if p < a)
        q2 = min(p for p in primes if p > a)
        flag(not wchk(q, q2 - q, ex2), "exception (%d, %d) is needed" % (a, b))

    if FAIL:
        print("FAILED:", len(FAIL))
        sys.exit(1)
    print("ALL PASS")


if __name__ == "__main__":
    main()
