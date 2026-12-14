"""Independent check of ErdosSwarm/Erdos324Small.lean (stdlib only).

Usage (from the repository root):
    python3 -I experiments/erdos324/small/check.py ErdosSwarm/Erdos324Small.lean [M]

It checks:
[1] the `chunk_k : checkRange lo len = true` lines tile b in [0, 201), and `pairs_le_200` splits
    b at the same boundaries;
[2] the module's checker (`root5Aux` bisection with fuel 64, `notFifth`, `checkYs` with fuel
    b + 2, `checkPair a b = checkYs (a^5 + b^5) a (b + 2) (b + 1)`), re-run in Python, returns
    true on every chunk, and walks the number of triples (a, b, y) the docstring states;
[3] by brute force, no two pairs a < b with b <= M (default 230) have the same a^5 + b^5.
    Since a collision partner of a pair with b <= 200 has d^5 < 2 * 200^5 < 230^5, M = 230
    covers every collision the theorem rules out;
[4] the fixture's numeric claims: 229^5 <= 199^5 + 200^5 < 230^5, root5Aux 244 64 0 10 = 3,
    notFifth 244 = true, notFifth 243 = false.

Failures set a flag (no assert), so `python3 -O` checks the same. Exit status 1 on any failure.
"""

import re
import sys

OK = True


def report(name, good, detail=""):
    global OK
    print(f"{name}: {'OK' if good else 'FAIL'}{(' ' + detail) if detail else ''}")
    if not good:
        OK = False


def root5_aux(t, f, lo, hi):
    while f > 0:
        if hi <= lo + 1:
            return lo
        mid = (lo + hi) // 2
        if mid ** 5 <= t:
            lo = mid
        else:
            hi = mid
        f -= 1
    return lo


def not_fifth(t, hi):
    r = root5_aux(t, 64, 0, hi)
    return r ** 5 < t < (r + 1) ** 5


def check_ys(s, hi, f, y, counter):
    while f > 0:
        if s < y ** 5:
            return True
        counter[0] += 1
        if not not_fifth(s - y ** 5, hi):
            return False
        f -= 1
        y += 1
    return False


def check_pair(a, b, counter):
    return check_ys(a ** 5 + b ** 5, a, b + 2, b + 1, counter)


def check_range(lo, length, counter):
    return all(check_pair(a, b, counter) for b in range(lo, lo + length) for a in range(b))


def main():
    if len(sys.argv) < 2:
        print("usage: check.py ErdosSwarm/Erdos324Small.lean [M]")
        sys.exit(2)
    src = open(sys.argv[1], encoding="utf-8").read()
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 230

    # [1] chunk coverage
    chunks = [(int(k), int(lo), int(ln)) for k, lo, ln in
              re.findall(r"theorem chunk_(\d+) : checkRange (\d+) (\d+) = true := by decide \+kernel", src)]
    chunks.sort()
    pos, tiled = 0, True
    for _, lo, ln in chunks:
        tiled = tiled and lo == pos
        pos = lo + ln
    report("[1] chunks tile b in [0, 201)", tiled and pos == 201 and len(chunks) == 4,
           str([(lo, ln) for _, lo, ln in chunks]))
    split = [int(x) for x in re.findall(r"rcases Nat\.lt_or_ge b (\d+)", src)]
    starts = [lo for _, lo, _ in chunks]
    bound = re.search(r"theorem pairs_le_200 : ∀ a b, a < b → b ≤ (\d+)", src)
    report("[1] pairs_le_200 splits b at the chunk starts", split == starts[1:]
           and bound is not None and int(bound.group(1)) + 1 == pos, f"split {split}")

    # [2] the checker, re-run
    counter = [0]
    results = [check_range(lo, ln, counter) for _, lo, ln in chunks]
    claimed = re.search(r"They\s+walk\s+(\d+)\s+triples", src)
    report("[2] checkRange true on every chunk", all(results), str(results))
    report("[2] triple count matches the docstring",
           claimed is not None and int(claimed.group(1)) == counter[0], f"walked {counter[0]}")
    # the walk is exactly the y with b < y, y^5 <= a^5 + b^5
    direct = 0
    for b in range(201):
        for a in range(b):
            s, y = a ** 5 + b ** 5, b + 1
            while y ** 5 <= s:
                direct += 1
                y += 1
    report("[2] walk = all (a, b, y) with a < b <= 200, b < y, y^5 <= a^5 + b^5",
           direct == counter[0], f"direct {direct}")

    # [3] brute force
    report("[3] 2 * 200^5 < 230^5 (partner bound)", 2 * 200 ** 5 < 230 ** 5)
    seen, dups = {}, []
    for b in range(M + 1):
        for a in range(b):
            s = a ** 5 + b ** 5
            if s in seen:
                dups.append((seen[s], (a, b)))
            seen[s] = (a, b)
    report(f"[3] no equal a^5 + b^5 among a < b <= {M}", not dups, f"{len(seen)} pairs, dups {dups[:3]}")

    # [4] fixture claims
    s = 199 ** 5 + 200 ** 5
    report("[4] 229^5 <= 199^5 + 200^5 < 230^5", 229 ** 5 <= s < 230 ** 5)
    report("[4] root5Aux 244 64 0 10 = 3, notFifth 244, not notFifth 243",
           root5_aux(244, 64, 0, 10) == 3 and not_fifth(244, 10) and not not_fifth(243, 10))
    c = [0]
    report("[4] checkPair 199 200 = true", check_pair(199, 200, c), f"{c[0]} values of y")

    print("ALL PASS" if OK else "FAILED")
    sys.exit(0 if OK else 1)


main()
