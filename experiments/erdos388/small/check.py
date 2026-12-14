"""Stdlib check for ErdosSwarm/Erdos388Small.lean.

Usage: python3 -I experiments/erdos388/small/check.py ErdosSwarm/Erdos388Small.lean [NCOMP]

Reads `known`, the bounds of `isPrimeSmall`, the chunks `theorem chunk_i : checkRange lo len =
true` and the case split in `scan_le_500` from the Lean file. Then:
0. checks `known` is (7, 7, 62, 4) and that the `isPrimeSmall` cap is at most (last divisor + 1)^2;
1. checks there is no sorry, admit or native_decide outside comments;
2. checks that the chunks cover 0..500 with no gap, and that `scan_le_500` cuts at the chunk
   boundaries;
3. re-runs each chunk with the module's semantics (`checkRange`, `scanK2` with fuel m2 + 2,
   `isPrimeSmall` by trial division below 52 for n < 2704, `checkPair` and `check` with fuel
   m2 + 1, `known` = (7, 7, 62, 4)) and checks it returns true;
4. independently (no prime-gap argument, no early stop) builds the table of all products
   (m1 + 1)...(m1 + k1) with k1 >= 4 and m1 + k1 <= 500, then for each m2 <= 500 and each
   k2 >= 4 with (m2 + 1)...(m2 + k2) <= m2! (the largest possible left side) looks the right side
   up, and checks that the FC set with m2 <= 500 is exactly {(7, 7, 62, 4)};
5. with NCOMP > 500, repeats 4 up to NCOMP (computation only, not Lean-checked).
Every check sets a flag; nothing relies on assert, so `python3 -O` checks the same.
"""
import argparse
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

KNOWN = (7, 7, 62, 4)  # replaced by the Lean file's `known` in main()
PRIME_CAP, TRIAL_LEN = 2704, 50  # replaced by the Lean file's `isPrimeSmall` in main()


def known(m, k, m2, k2):
    return (m, k, m2, k2) == KNOWN


def check(m2, k2, v, m, f, j, p):
    while True:
        if f == 0:
            return False
        if v <= p:
            return p != v or known(m, j, m2, k2)
        if m + j < m2:
            f, j, p = f - 1, j + 1, p * (m + j + 1)
        else:
            return True


def check_pair(m2, k2, v):
    return 2 <= v and all(check(m2, k2, v, m, m2 + 1, 0, 1) for m in range(m2))


def is_prime_small(n):
    return 2 <= n < PRIME_CAP and all(n < d * d or n % d != 0 for d in range(2, 2 + TRIAL_LEN))


def scan_k2(m2, f, k, v, stats):
    while True:
        if f == 0:
            return False
        if is_prime_small(m2 + k + 1):
            return True
        v2 = v * (m2 + k + 1)
        if k + 1 >= 4:
            stats["pairs"] += 1
            if not check_pair(m2, k + 1, v2):
                return False
        f, k, v = f - 1, k + 1, v2


def check_range(lo, length, stats):
    return all(scan_k2(m2, m2 + 2, 0, 1, stats) for m2 in range(lo, lo + length))


# --- independent computation ------------------------------------------------------------------

def asc(m, k):
    p = 1
    for i in range(1, k + 1):
        p *= m + i
    return p


def fc_set(n):
    """{(m1, k1, m2, k2) | 3 < k1, 3 < k2, m1 + k1 <= m2 <= n, asc m1 k1 = asc m2 k2}."""
    table = {}
    for k1 in range(4, n + 1):
        for m1 in range(0, n - k1 + 1):
            table.setdefault(asc(m1, k1), []).append((m1, k1))
    hits = set()
    for m2 in range(0, n + 1):
        cap = math.factorial(m2)
        v = asc(m2, 3)
        k2 = 3
        while True:
            k2 += 1
            v *= m2 + k2
            if v > cap:
                break
            for (m1, k1) in table.get(v, ()):
                if m1 + k1 <= m2:
                    hits.add((m1, k1, m2, k2))
    return hits


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lean")
    ap.add_argument("ncomp", nargs="?", type=int, default=500)
    a = ap.parse_args()
    if a.ncomp < 500:
        ap.error("NCOMP must be at least 500")
    src = open(a.lean, encoding="utf-8").read()
    code = strip_comments(src)

    global KNOWN, PRIME_CAP, TRIAL_LEN
    mk = re.search(r"def known \(m k m2 k2 : ℕ\) : Bool := m == (\d+) && k == (\d+) && "
                   r"m2 == (\d+) && k2 == (\d+)", code)
    mp = re.search(r"decide \(2 ≤ n\) && decide \(n < (\d+)\) &&\s*"
                   r"\(List\.range' 2 (\d+)\)\.all \(fun d => decide \(n < d \* d\) \|\| n % d != 0\)",
                   code)
    if not mk or not mp:
        print("FAILED: cannot parse `known` or `isPrimeSmall`")
        print("SOME CHECKS FAILED")
        return 1
    KNOWN = tuple(int(x) for x in mk.groups())
    PRIME_CAP, TRIAL_LEN = int(mp.group(1)), int(mp.group(2))
    if KNOWN != (7, 7, 62, 4):
        fail(f"known = {KNOWN}, expected (7, 7, 62, 4)")
    # trial division by 2..TRIAL_LEN+1 certifies primality only below (TRIAL_LEN + 2)^2
    if PRIME_CAP > (TRIAL_LEN + 2) ** 2:
        fail(f"isPrimeSmall cap {PRIME_CAP} > ({TRIAL_LEN} + 2)^2")
    print(f"[0] known = {KNOWN}, isPrimeSmall: n < {PRIME_CAP}, trial d in 2..{TRIAL_LEN + 1}")

    # 1
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(r"\b" + bad + r"\b", code):
            fail(f"{bad} outside comments")
    print("[1] no sorry/admit/native_decide outside comments")

    # 2
    chunks = [(int(i), int(lo), int(ln)) for i, lo, ln in re.findall(
        r"theorem chunk_(\d+) : checkRange (\d+) (\d+) = true := by decide \+kernel", code)]
    if [c[0] for c in chunks] != list(range(len(chunks))) or not chunks:
        fail(f"chunk names {[c[0] for c in chunks]}")
    pos = 0
    for _, lo, ln in chunks:
        if lo != pos:
            fail(f"chunk at {lo}, expected {pos}")
        pos = lo + ln
    if pos != 501:
        fail(f"chunks end at {pos}, expected 501 (m2 <= 500)")
    m = re.search(r"theorem scan_le_500.*?(?=\ntheorem|\n/--)", code, re.S)
    cuts = [int(c) for c in re.findall(r"Nat\.lt_or_ge m2 (\d+)", m.group(0))] if m else []
    if cuts != [lo + ln for _, lo, ln in chunks[:-1]]:
        fail(f"scan_le_500 cuts {cuts} vs chunk ends {[lo + ln for _, lo, ln in chunks[:-1]]}")
    if not re.search(r"theorem scan_le_500 \{m2 : ℕ\} \(hm : m2 ≤ 500\)", code):
        fail("scan_le_500 statement changed")
    print(f"[2] {len(chunks)} chunks cover 0..500, cuts {cuts}")

    # 3
    stats = {"pairs": 0}
    for i, lo, ln in chunks:
        if not check_range(lo, ln, stats):
            fail(f"chunk_{i} = checkRange {lo} {ln} is false")
    print(f"[3] all chunks true under the module's semantics ({stats['pairs']} pairs (m2, k2))")

    # 4
    hits = fc_set(500)
    if hits != {(7, 7, 62, 4)}:
        fail(f"independent FC set with m2 <= 500: {sorted(hits)}")
    if not re.search(r"\{x \| x\.2\.2\.1 ≤ 500\} = \{\(7, 7, 62, 4\)\}", code):
        fail("erdos_388_inter_le_500 statement does not name {(7, 7, 62, 4)}")
    print(f"[4] independent table: FC set with m2 <= 500 = {sorted(hits)}")

    # 5
    if a.ncomp > 500:
        hits = fc_set(a.ncomp)
        print(f"[5] computation only: FC set with m2 <= {a.ncomp} = {sorted(hits)}")

    print("ALL PASS" if ok else "SOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
