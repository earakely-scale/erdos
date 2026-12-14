"""Stdlib check for ErdosSwarm/Erdos1135Small.lean.

Usage: python3 -I experiments/erdos1135/small/check.py ErdosSwarm/Erdos1135Small.lean

Reads the blocks `chunk_i : (List.range' a m 4).all (fun n => drops n f n) = true` and checks
that together they list every n ≡ 3 (mod 4) with 3 ≤ n ≤ N exactly once, that they share one
fuel f, and that `drops_le`, `drop_le` and `collatz_le_N` name the same N and f. Then, with
separate code, checks that every such n drops below itself within f terms, recomputes the
docstring numbers (largest stopping time 287, at 626331), and as a sanity check of the step
function, the largest number of steps to 1 for n ≤ N (524, from 837799).
"""
import re
import sys


def collatz(x):
    return 3 * x + 1 if x % 2 else x // 2


def stopping_time(n):
    """Least k ≥ 1 with collatz^k(n) < n (n ≥ 2)."""
    x, k = n, 0
    while True:
        x = collatz(x)
        k += 1
        if x < n:
            return k


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    src = open(sys.argv[1], encoding="utf-8").read()
    chunks = re.findall(
        r"theorem chunk_(\d+) : \(List\.range' (\d+) (\d+) 4\)\.all "
        r"\(fun n => drops n (\d+) n\) = true := by\n  decide \+kernel", src)
    assert len(chunks) == 10, len(chunks)
    assert [int(c[0]) for c in chunks] == list(range(10))
    fuels = {int(c[3]) for c in chunks}
    assert len(fuels) == 1, fuels
    fuel = fuels.pop()
    listed = []
    for _, a, m, _ in chunks:
        listed += range(int(a), int(a) + 4 * int(m), 4)
    N = 1000000
    assert sorted(listed) == list(range(3, N + 1, 4)), "blocks do not cover 3 mod 4 up to N"
    assert len(listed) == len(set(listed))
    # The dispatch in drops_le sends n < 100000 (i + 1) to chunk_i.
    for i in range(9):
        assert f"by_cases c{i} : n < {100000 * (i + 1)}\n  · exact of_chunk chunk_{i} " in src, i
    assert "exact of_chunk chunk_9 " in src
    assert f"drops n {fuel} n = true" in src
    assert f"theorem drops_le (n : ℕ) (h : n % 4 = 3) (hN : n ≤ {N})" in src
    assert f"theorem drop_le (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ {N})" in src
    assert f"exists_of_drops n {fuel} n (drops_le n h h2)" in src
    assert f"theorem collatz_le_{N} (n : ℕ) (hn : n > 0) (hN : n ≤ {N})" in src
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    for bad in ("sorry", "admit", "native_decide"):
        assert bad not in code, bad

    # drops n f n checks the terms x_0 = n, ..., x_{f-1}; x_0 = n is not below n,
    # so it holds iff the stopping time is at most f - 1.
    worst, arg = 0, None
    for n in listed:
        k = stopping_time(n)
        assert k <= fuel - 1, (n, k)
        if k > worst:
            worst, arg = k, n
    assert (worst, arg) == (287, 626331), (worst, arg)
    # Residues 0, 1, 2 mod 4 (n ≥ 2): stopping time 1 (even) or 3 (n ≡ 1 mod 4).
    for n in range(2, N + 1):
        if n % 4 != 3:
            assert stopping_time(n) == (1 if n % 2 == 0 else 3), n

    # Total stopping times: steps from n to 1, built from the value first below n.
    # The largest for n ≤ 10⁶ is the well-known 524 steps, from 837799.
    total = [0] * (N + 1)
    for n in range(2, N + 1):
        x, k = n, 0
        while x >= n:
            x = collatz(x)
            k += 1
        total[n] = k + total[x]
    best = max(range(1, N + 1), key=lambda n: total[n])
    assert (total[best], best) == (524, 837799), (total[best], best)
    print("ALL PASS")


if __name__ == "__main__":
    main()
