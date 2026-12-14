"""Independent check for ErdosSwarm/Erdos382Eleven.lean (Erdős #382 parts.ii for k ≤ 11).

Standard library only. Usage:
    python3 -I experiments/erdos382/eleven/check.py ErdosSwarm/Erdos382Eleven.lean

1. Reads the witness pair (u, v) from `largestPrimeRepeated_<u> : LargestPrimeRepeated u v`
   and the prime p from `(p := <p>)` in the Lean file. Checks v - u = 11, u = 111460496439 and
   that `erdos_382_parts_ii_le_11` uses that pair.
2. Reads the eleven certificate lists `exact ⟨[...], by decide⟩` of `exists_factor_list` in
   order. Checks that the i-th list has product u + i, and that every entry is in [1, p].
3. Checks that p is prime and p² lies in [u, v] (by trial division).
4. Independently of the lists: factors each of u..v by trial division and checks FC's
   LargestPrimeRepeated u v: 1 ≤ u ≤ v, 2 ≤ v, and the largest prime of the product is p
   with exponent ≥ 2, and the docstring's "largest other prime" is the largest prime of the
   product other than p.
5. Checks that the factorisation bullets in the module docstring match the trial division.
"""
import argparse
import re


def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def is_prime(n):
    return n >= 2 and factor(n) == {n: 1}


SUP = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")


def parse_doc_factorisation(s):
    """'2² · 181 · 1409' -> {2: 2, 181: 1, 1409: 1}"""
    f = {}
    for part in s.split("·"):
        part = part.strip()
        m = re.fullmatch(r"(\d+)([⁰¹²³⁴⁵⁶⁷⁸⁹]*)", part)
        assert m, f"bad factor {part!r}"
        e = int(m.group(2).translate(SUP)) if m.group(2) else 1
        b = int(m.group(1))
        f[b] = f.get(b, 0) + e
    return f


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_file")
    a = ap.parse_args()
    src = open(a.lean_file, encoding="utf-8").read()

    pairs = [(int(x), int(y)) for t, x, y in
             re.findall(r"theorem largestPrimeRepeated_(\d+) : LargestPrimeRepeated (\d+) (\d+)", src)
             if t == x]
    assert pairs == [(111460496439, 111460496450)], pairs
    u, v = pairs[0]
    assert v - u == 11
    assert re.search(r"erdos_382_parts_ii_le_11 :.*?⟨%d, %d, largestPrimeRepeated_%d" % (u, v, u),
                     src, re.S), "le_11 does not use the witness pair"
    ps = [int(x) for x in re.findall(r"\(p := (\d+)\)", src)]
    assert len(ps) == 1, ps
    p = ps[0]
    print(f"[1] witness (u, v) = ({u}, {v}), v - u = {v - u}, p = {p}: OK")

    body = src.split("theorem exists_factor_list", 1)[1].split("theorem largestPrimeRepeated_", 1)[0]
    lists = [[int(x) for x in grp.split(",")]
             for grp in re.findall(r"exact ⟨\[([\d, ]+)\], by decide⟩", body)]
    assert len(lists) == v - u + 1, len(lists)
    bound = re.search(r"∀ a ∈ l, 0 < a ∧ a ≤ (\d+)", body)
    assert bound and int(bound.group(1)) == p, "certificate bound is not p"
    for i, l in enumerate(lists):
        prod = 1
        for x in l:
            assert 1 <= x <= p, (u + i, x)
            prod *= x
        assert prod == u + i, (u + i, l, prod)
    print(f"[2] {len(lists)} certificate lists: products are {u}..{v}, entries in [1, {p}]: OK")

    assert is_prime(p)
    assert u <= p * p <= v
    print(f"[3] {p} is prime, {p}² = {p * p} in [{u}, {v}]: OK")

    facs = {m: factor(m) for m in range(u, v + 1)}
    tot = {}
    for m in range(u, v + 1):
        for q, e in facs[m].items():
            tot[q] = tot.get(q, 0) + e
    big = max(tot)
    assert 1 <= u <= v and 2 <= v
    assert big == p and tot[p] >= 2, (big, tot[big])
    for m in range(u, v + 1):
        assert all(is_prime(q) for q in facs[m])
    other = re.search(r"the largest other prime is `(\d+)`", src)
    assert other and int(other.group(1)) == max(q for q in tot if q != p), "largest other prime"
    print(f"[4] trial division: largest prime of the product is {big}, exponent {tot[big]}; "
          f"largest other prime {other.group(1)}; LargestPrimeRepeated {u} {v} holds: OK")

    doc = src.split("-/", 1)[0]
    bullets = re.findall(r"\* `(\d+) = ([^`]+)`", doc)
    assert [int(m) for m, _ in bullets] == list(range(u, v + 1)), bullets
    for m, rhs in bullets:
        assert parse_doc_factorisation(rhs) == facs[int(m)], (m, rhs)
    print(f"[5] {len(bullets)} docstring factorisations match trial division: OK")
    print("ALL PASS")


if __name__ == "__main__":
    main()
