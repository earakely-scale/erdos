"""Stdlib check for ErdosSwarm/Erdos1094Small.lean.

Usage: python3 -I experiments/erdos1094/small/check.py ErdosSwarm/Erdos1094Small.lean [NCOMP]

Reads `exceptions`, the `isExc` bound, the chunks `theorem chunk_i : checkRange lo len = true` and
the case split in `okPair_le_1000` from the Lean file. Then:
1. checks there is no sorry, admit or native_decide outside comments;
2. checks that the chunks cover 0..1000 with no gap, and that `okPair_le_1000` sends each n to a
   chunk that covers it;
3. re-runs each chunk with the module's semantics (`c` updated by c * (n - k) / (k + 1), `small`
   over d in range'(2, M - 1), `isExc` with its n bound) and checks it returns true;
4. independently (math.comb and the least prime factor by trial division) computes the set
   {(n, k) | 0 < k, 2k <= n <= 1000, minFac C(n, k) > max(n // k, k)} and checks that it equals
   the 14 pairs of `exceptions` and of the statement of `erdos_1094_inter_le_1000`;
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


def least_prime_factor(c):
    if c % 2 == 0:
        return 2
    d = 3
    while d * d <= c:
        if c % d == 0:
            return d
        d += 2
    return c


def small(c, m):
    return any(c % d == 0 for d in range(2, 2 + max(m - 1, 0)))


def scan_n(n, exc, bound):
    """scanK n (n + 1) 1 n."""
    c, k = n, 1
    for _ in range(n + 1):
        if n < 2 * k:
            return True
        is_exc = n <= bound and (n, k) in exc
        if not (2 <= c and small(c, max(n // k, k)) == (not is_exc)):
            return False
        c = c * (n - k) // (k + 1)
        k += 1
    return False


def direct(nmax):
    hits = []
    for n in range(2, nmax + 1):
        for k in range(1, n // 2 + 1):
            if least_prime_factor(math.comb(n, k)) > max(n // k, k):
                hits.append((n, k))
    return hits


def main():
    src = open(sys.argv[1]).read()
    code = strip_comments(src)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(r"\b" + bad + r"\b", code):
            fail("found " + bad)
    m = re.search(r"def exceptions : List \(ℕ × ℕ\) :=\s*\[(.*?)\]", code, re.S)
    exc = [tuple(map(int, t)) for t in re.findall(r"\((\d+), (\d+)\)", m.group(1))]
    bound = int(re.search(r"decide \(n ≤ (\d+)\) && decide \(\(n, k\) ∈ exceptions\)", code).group(1))
    st = re.search(r"theorem erdos_1094_inter_le_1000 :(.*?):= by", code, re.S).group(1)
    st_pairs = [tuple(map(int, t)) for t in re.findall(r"\((\d+), (\d+)\)", st.split("} =", 1)[1])]
    chunks = [(int(a), int(b)) for a, b in re.findall(r"theorem chunk_\d+ : checkRange (\d+) (\d+) = true := by decide \+kernel", code)]
    print("exceptions:", len(exc), "isExc bound:", bound, "chunks:", chunks)
    if max(n for n, _ in exc) > bound:
        fail("an exception lies above the isExc bound")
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
    for lo, ln in chunks:
        if not all(scan_n(n, set(exc), bound) for n in range(lo, lo + ln)):
            fail("chunk %d %d fails" % (lo, ln))
    # 4. independent computation
    hits = direct(1000)
    if sorted(hits) != sorted(exc) or sorted(st_pairs) != sorted(exc) or len(exc) != 14:
        fail("exceptions %s, statement %s, direct %s" % (exc, st_pairs, hits))
    if len(sys.argv) > 2:
        ncomp = int(sys.argv[2])
        more = direct(ncomp)
        print("computation only: hits with n <= %d:" % ncomp, more)
        if sorted(more) != sorted(exc):
            fail("new hits up to %d" % ncomp)
    print("ALL PASS" if ok else "SOME CHECKS FAILED")
    sys.exit(0 if ok else 1)


main()
