"""Stdlib check for ErdosSwarm/Erdos409SigmaTenK.lean.

Usage: python3 -I experiments/erdos409/sigma-tenk/check.py ErdosSwarm/Erdos409SigmaTenK.lean

Reads the blocks `reach_i : (List.range' a m).all (reaches f) = true`, checks that they cover
2..N with no gap, and that `all_reach` and the two FC theorems name N and f. Then checks with
separate code (σ from the prime factorisation, primality by trial division up to √v) that
every 2 ≤ n ≤ N reaches a prime under v ↦ σ(v) − 1 within f terms, and checks the docstring's
longest orbit and largest prime. It also checks the module's paired √n divisor sum against the
plain divisor sum for every v ≤ 20000 and on every orbit value.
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


def sigma(n):
    s = 1
    for p, e in factor(n).items():
        s *= (p ** (e + 1) - 1) // (p - 1)
    return s


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sq(n):
    """The module's `sq n 1 n`: x + n/x over x ∣ n with x² < n, plus x when x² = n."""
    s, d = 0, 1
    while d * d <= n:
        if n % d == 0:
            s += d if d * d == n else d + n // d
        d += 1
    return s


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    src = open(sys.argv[1], encoding="utf-8").read()
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    for bad in ("sorry", "admit", "native_decide", "set_option"):
        assert not re.search(r"\b%s\b" % bad, code), bad
    blocks = re.findall(
        r"theorem reach_(\d+) : \(List\.range' (\d+) (\d+)\)\.all \(reaches (\d+)\) = true"
        r" := by decide \+kernel", src)
    assert blocks, "no reach_ blocks"
    fuels = {int(b[3]) for b in blocks}
    assert len(fuels) == 1, fuels
    fuel = fuels.pop()
    nxt = 2
    for i, (k, a, m, _) in enumerate(blocks):
        assert int(k) == i and int(a) == nxt, (k, a, nxt)
        nxt = int(a) + int(m)
    N = nxt - 1
    assert re.search(r"theorem all_reach \(n : ℕ\) \(h1 : 2 ≤ n\) \(h2 : n ≤ %d\) :\s*"
                     r"reaches %d n = true" % (N, fuel), src), "all_reach"
    for name in ("sigma_termination_le_%d" % N, "sigma_prime_termination_le_%d" % N):
        assert re.search(r"theorem %s\b" % name, src), name
    worst, top = (0, 0), (0, 0)
    for n in range(2, N + 1):
        v, i = n, 0
        while not is_prime(v):
            assert sq(v) == sigma(v), v
            v = sigma(v) - 1
            i += 1
            assert i < fuel, (n, i)
        worst = max(worst, (i, n))
        top = max(top, (v, n))
    for n in range(1, 20001):
        assert sq(n) == sigma(n), n
    for n in range(1, 3000):
        assert sigma(n) == sum(d for d in range(1, n + 1) if n % d == 0), n
    doc = re.search(r"The longest orbit is that of `(\d+)`, which needs (\d+) steps; the largest "
                    r"prime reached\s+is `(\d+)`, from `(\d+)`", src)
    assert doc, "docstring orbit sentence"
    assert (int(doc.group(1)), int(doc.group(2))) == (worst[1], worst[0]), doc.groups()
    assert (int(doc.group(3)), int(doc.group(4))) == top, doc.groups()
    print("N = %d, fuel = %d, %d blocks" % (N, fuel, len(blocks)))
    print("longest orbit: n = %d, %d steps" % (worst[1], worst[0]))
    print("largest prime reached: %d (from n = %d)" % top)
    print("ALL PASS")


if __name__ == "__main__":
    main()
