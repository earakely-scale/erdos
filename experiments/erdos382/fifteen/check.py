"""Independent check for ErdosSwarm/Erdos382Fifteen.lean (Erdős #382 parts.ii for k ≤ 15).

Standard library only. Usage:
    python3 -I experiments/erdos382/fifteen/check.py ErdosSwarm/Erdos382Fifteen.lean

1. Reads the witness pair (u, v) from `largestPrimeRepeated_<u> : LargestPrimeRepeated u v`
   and the prime p from `(p := <p>)` in the Lean file. Checks v - u = 15, u = 52629641927627 and
   that `erdos_382_parts_ii_le_15` uses that pair.
2. Reads the sixteen certificate lists `exact ⟨[...], by decide⟩` of `exists_factor_list` in
   order. Checks that the i-th list has product u + i, and that every entry is in [1, p].
3. Checks that p is prime and p² lies in [u, v] (by trial division).
4. Independently of the lists: factors each of u..v by trial division and checks FC's
   LargestPrimeRepeated u v: 1 ≤ u ≤ v, 2 ≤ v, and the largest prime of the product is p
   with exponent ≥ 2, and the docstring's "largest other prime" is the largest prime of the
   product other than p.
5. Checks that the factorisation bullets in the module docstring match the trial division.
6. Re-checks the search log against the docstring (by default ps_5e5_1e8.log beside this
   script; another path with --log, or --no-log to skip). Every listed
   window has u <= p² <= v and v - u = len, and the first p with len = 12, 13 and 15 are
   660683, 4237033 and 7254629, as the docstring says. The witness is the first window with
   len >= 15, and the docstring's (u, v) is its log row.
"""
import argparse
import os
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
    ap.add_argument("--log", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "ps_5e5_1e8.log"),
                    help="search log (default: ps_5e5_1e8.log beside this script)")
    ap.add_argument("--no-log", action="store_true", help="skip check 6 (the search log)")
    a = ap.parse_args()
    if not a.no_log and not os.path.isfile(a.log):
        ap.error(f"search log {a.log} not found (pass --log PATH or --no-log)")
    src = open(a.lean_file, encoding="utf-8").read()

    pairs = [(int(x), int(y)) for t, x, y in
             re.findall(r"theorem largestPrimeRepeated_(\d+) :\s+LargestPrimeRepeated (\d+) (\d+)", src)
             if t == x]
    assert pairs == [(52629641927627, 52629641927642)], pairs
    u, v = pairs[0]
    assert v - u == 15
    assert re.search(r"erdos_382_parts_ii_le_15 :.*?⟨%d, %d, largestPrimeRepeated_%d" % (u, v, u),
                     src, re.S), "le_15 does not use the witness pair"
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
    if not a.no_log:
        rows = []
        for line in open(a.log, encoding="utf-8"):
            if line.startswith("#") or not line.strip():
                continue
            m = re.fullmatch(r"p=(\d+) j=1 m=(\d+) u=(\d+) v=(\d+) len=(\d+)\n?", line)
            if not m:
                ap.error(f"bad log line {line!r}")
            lp, lm, lu, lv, ll = map(int, m.groups())
            assert lm == lp * lp and lu <= lm <= lv and lv - lu == ll >= 12, line
            rows.append((lp, lu, lv, ll))
        assert [r[0] for r in rows] == sorted(r[0] for r in rows), "log not sorted by p"
        first = {}
        for lp, lu, lv, ll in rows:
            first.setdefault(ll, (lp, lu, lv))
        assert first[12][0] == 660683 and first[13][0] == 4237033 and first[15][0] == 7254629, first
        doc_first = re.search(r"`v - u = 12`,\s*`13` and `15` first occur at `p = (\d+)`, `(\d+)` and `(\d+)`", src)
        assert doc_first and tuple(map(int, doc_first.groups())) == (660683, 4237033, 7254629)
        ge15 = [r for r in rows if r[3] >= 15]
        assert ge15[0] == (p, u, v, 15), ge15[0]
        print(f"[6] log: {len(rows)} windows; first len 12/13/15 at p = 660683/4237033/7254629; "
              f"first len >= 15 is the witness: OK")
    print("ALL PASS")


if __name__ == "__main__":
    main()
