"""Stdlib check for ErdosSwarm/Erdos1093Small.lean.

Usage: python3 -I experiments/erdos1093/small/check.py ErdosSwarm/Erdos1093Small.lean [NCOMP]

Reads `hits`, the `isHit` bound, the chunks `theorem chunk_i : checkRange lo len = true` and the
case split in `okPair_le_1000` from the Lean file. Then:
1. checks there is no sorry, admit or native_decide outside comments;
2. checks that the chunks cover 0..1000 with no gap, and that `okPair_le_1000` sends each n to a
   chunk that covers it;
3. re-runs each chunk with the module's semantics (`scanK n (n + 1) 2 (n * (n - 1) / 2)`, `c`
   updated by c * (n - k) / (k + 1), `small` over d in range'(2, k - 1), `defB` counting i < k
   with n - i != 0 and (k!)^(n - i) % (n - i) == 0, `isHit` with its n bound) and checks it
   returns true;
4. independently (Kummer carries for "p | C(n, k)" over primes p <= k, and the largest prime
   factor by trial division for k-smoothness) computes the FC set
   {(k, n) | 2k <= n <= 1000, deficiency n k > 1, every prime factor of C(n, k) exceeds k}
   over all k >= 0 and checks that it equals `hits` and the statement of
   `erdos_1093_parts_ii_inter_le_1000`;
5. with NCOMP > 1000, repeats 4 up to NCOMP (computation only, not Lean-checked).
Every check sets a flag; nothing relies on assert, so `python3 -O` checks the same.
"""
import math
import re
import sys

ok = True


def fail(msg):
    global ok
    ok = False
    print("FAILED:", msg)


def strip_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


# --- module semantics -------------------------------------------------------------------------

def small(c, m):
    return any(c % d == 0 for d in range(2, 2 + max(m - 1, 0)))


def def_b(n, k):
    f = math.factorial(k)
    cnt = 0
    for i in range(k):
        m = max(n - i, 0)
        if m != 0 and pow(f, m, m) == 0:
            cnt += 1
    return cnt


def scan_n(n, hit_set, bound):
    """scanK n (n + 1) 2 (n * (n - 1) / 2)."""
    c, k = n * max(n - 1, 0) // 2, 2
    for _ in range(n + 1):
        if n < 2 * k:
            return True
        is_hit = n <= bound and (k, n) in hit_set
        ok_pair = 2 <= c and ((not small(c, k)) and 1 < def_b(n, k)) == is_hit
        if not ok_pair:
            return False
        c = c * (n - k) // (k + 1)
        k += 1
    return False


# --- independent computation ------------------------------------------------------------------

def primes_upto(m):
    s = bytearray([1]) * (m + 1)
    s[0:2] = b"\0\0"
    for i in range(2, int(m ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(m + 1) if s[i]]


def carries(a, b, p):
    """Kummer: p | C(a + b, a) iff adding a and b in base p carries."""
    c = 0
    while a or b or c:
        s = a % p + b % p + c
        c = 1 if s >= p else 0
        if c:
            return True
        a //= p
        b //= p
    return False


def gpf(m):
    g, d = 1, 2
    while d * d <= m:
        while m % d == 0:
            g, m = d, m // d
        d += 1
    return max(g, m) if m > 1 else g


def direct(nmax):
    P = primes_upto(nmax)
    out = []
    for n in range(0, nmax + 1):
        for k in range(0, n // 2 + 1):
            if any(carries(k, n - k, p) for p in P if p <= k):
                continue
            d = sum(1 for i in range(k) if n - i > 0 and gpf(n - i) <= k)
            if d > 1:
                out.append((k, n))
    return out


def main():
    src = open(sys.argv[1]).read()
    code = strip_comments(src)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(r"\b" + bad + r"\b", code):
            fail("found " + bad)
    m = re.search(r"def hits : List \(ℕ × ℕ\) :=\s*\[(.*?)\]", code, re.S)
    hits = [tuple(map(int, t)) for t in re.findall(r"\((\d+), (\d+)\)", m.group(1))]
    bound = int(re.search(r"decide \(n ≤ (\d+)\) && decide \(\(k, n\) ∈ hits\)", code).group(1))
    st = re.search(r"theorem erdos_1093_parts_ii_inter_le_1000 :(.*?):= by", code, re.S).group(1)
    st_pairs = [tuple(map(int, t)) for t in re.findall(r"\((\d+), (\d+)\)", st.split("} =", 1)[1])]
    chunks = [(int(a), int(b)) for a, b in re.findall(
        r"theorem chunk_\d+ : checkRange (\d+) (\d+) = true := by decide \+kernel", code)]
    print("hits:", len(hits), "isHit bound:", bound, "chunks:", chunks)
    if max(n for _, n in hits) > bound:
        fail("a hit lies above the isHit bound")
    # 2. coverage
    pos = 0
    for lo, ln in chunks:
        if lo != pos:
            fail("chunk gap at %d" % pos)
        pos = lo + ln
    if pos < 1001:
        fail("chunks stop at %d" % pos)
    split = [int(x) for x in re.findall(r"Nat.lt_or_ge n (\d+)", code)]
    if split != [lo + ln for lo, ln in chunks[:-1]]:
        fail("case split %s does not match the chunks" % split)
    # 3. re-run the chunks
    hs = set(hits)
    for lo, ln in chunks:
        if not all(scan_n(n, hs, bound) for n in range(lo, lo + ln)):
            fail("chunk %d %d fails" % (lo, ln))
    # 4. independent computation
    found = direct(1000)
    print("independent n <= 1000:", found)
    if sorted(found) != sorted(hits) or sorted(st_pairs) != sorted(hits) or len(hits) != 9:
        fail("hits %s, statement %s, direct %s" % (hits, st_pairs, found))
    if len(sys.argv) > 2:
        ncomp = int(sys.argv[2])
        more = direct(ncomp)
        print("computation only: (k, n) with n <= %d:" % ncomp, more)
    print("ALL PASS" if ok else "SOME CHECKS FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
