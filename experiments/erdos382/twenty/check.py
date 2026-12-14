"""Independent check for ErdosSwarm/Erdos382Twenty.lean (Erdős #382 parts.ii for k ≤ 20).

Standard library only. Usage:
    python3 -I experiments/erdos382/twenty/check.py ErdosSwarm/Erdos382Twenty.lean

1. Reads the witness pair (u, v) from `largestPrimeRepeated_<u> : LargestPrimeRepeated u v`
   and the prime p from `(p := <p>)` in the Lean file. Checks v - u = 20, u = 14083836969988510181 and
   that `erdos_382_parts_ii_le_20` uses that pair.
2. Reads the twenty-one certificate lists `exact ⟨[...], by decide⟩` of `exists_factor_list` in
   order. Checks that the i-th list has product u + i, and that every entry is in [1, p].
3. Checks that p is prime (trial division) and p² lies in [u, v], and the Pratt certificate of
   `prime_3752843851`: the list factors p - 1 into prime powers, the witness a has
   a^(p-1) ≡ 1 and a^((p-1)/q) ≢ 1 (mod p) for each listed q.
4. Independently of the lists: factors each of u..v (trial division to 10^6, then Pollard rho; every
   factor found is then proved prime by trial division, which is cheap since all are ≤ p < 2^32)
   and checks FC's LargestPrimeRepeated u v: 1 ≤ u ≤ v, 2 ≤ v, and the largest prime of the
   product is p with exponent ≥ 2, and the docstring's "largest other prime" is the largest prime
   of the product other than p.
5. Checks that the factorisation bullets in the module docstring match step 4.
6. Re-checks the search logs against the docstring (by default ps_35e8_4275e8.log beside this
   script, ../nineteen/ps_21e8_35e8.log, ../eighteen/ps_4e8_21e8.log, ../seventeen/ps_1e8_4e8.log
   and ../fifteen/ps_5e5_1e8.log; other paths with --log / --log19 / --log18 / --log17 / --log15,
   or --no-log to skip). The "done" lines of ps_35e8_4275e8.log cover 3.5*10^9..4.275*10^9 with no
   gap; every listed window has m = p^2, u <= p^2 <= v and v - u = len >= 16; the first window
   with len >= 20 is the witness, at the p the docstring names, and no window has len >= 21;
   ps_21e8_35e8.log (2.1*10^9 <= p <= 3.5*10^9, gap-free) has max len 19, ps_4e8_21e8.log
   (4*10^8 <= p <= 2.1*10^9, gap-free) max len 18, ps_1e8_4e8.log (10^8 <= p <= 4*10^8) max len 17
   and ps_5e5_1e8.log (p <= 10^8) max len 15.
"""
import argparse
import math
import os
import re


def td_factor(n):
    """Plain trial division (used for primality of numbers < 2^32 only)."""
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
    if n >= 1 << 32:
        raise ValueError(f"is_prime: {n} too large for trial division here")
    return n >= 2 and td_factor(n) == {n: 1}


def probable_prime(n):
    """Miller-Rabin with the first 12 prime bases (only used to stop rho on a prime cofactor;
    such a factor would then fail the caller's is_prime check)."""
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    """A nontrivial divisor of the composite odd n (Pollard rho, Floyd cycle; deterministic seeds)."""
    for c in range(1, 200):
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"rho failed on {n}")


def factor(n):
    """Full factorisation: trial division to 10^6, then rho. A remaining cofactor is split by rho
    unless it is < 10^12 (then it is prime, having no factor below 10^6); every reported prime
    factor is re-checked with is_prime by the caller."""
    f = {}
    d = 2
    while d < 10 ** 6 and d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m < 10 ** 12 or probable_prime(m):
            f[m] = f.get(m, 0) + 1
            continue
        k = rho(m)
        stack += [k, m // k]
    return f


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
    ap.add_argument("--log", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "ps_35e8_4275e8.log"),
                    help="search log (default: ps_35e8_4275e8.log beside this script)")
    ap.add_argument("--log19", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nineteen", "ps_21e8_35e8.log"),
                    help="k <= 19 search log (default: ../nineteen/ps_21e8_35e8.log)")
    ap.add_argument("--log18", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "eighteen", "ps_4e8_21e8.log"),
                    help="k <= 18 search log (default: ../eighteen/ps_4e8_21e8.log)")
    ap.add_argument("--log17", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "seventeen", "ps_1e8_4e8.log"),
                    help="k <= 17 search log (default: ../seventeen/ps_1e8_4e8.log)")
    ap.add_argument("--log15", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "fifteen", "ps_5e5_1e8.log"),
                    help="k <= 15 search log (default: ../fifteen/ps_5e5_1e8.log)")
    ap.add_argument("--no-log", action="store_true", help="skip check 6 (the search log)")
    a = ap.parse_args()
    for path in ([] if a.no_log else [a.log, a.log19, a.log18, a.log17, a.log15]):
        if not os.path.isfile(path):
            ap.error(f"search log {path} not found (pass --log/--log19/--log18/--log17/--log15 PATH or --no-log)")
    src = open(a.lean_file, encoding="utf-8").read()

    pairs = [(int(x), int(y)) for t, x, y in
             re.findall(r"theorem largestPrimeRepeated_(\d+) :\s+LargestPrimeRepeated (\d+) (\d+)", src)
             if t == x]
    assert pairs == [(14083836969988510181, 14083836969988510201)], pairs
    u, v = pairs[0]
    assert v - u == 20
    assert re.search(r"erdos_382_parts_ii_le_20 :.*?⟨%d, %d, largestPrimeRepeated_%d" % (u, v, u),
                     src, re.S), "le_20 does not use the witness pair"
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
    cert = re.findall(r"prime_of_lucas (\d+) (\d+) \[([^\]]*)\]", src)
    assert len(cert) == 1 and int(cert[0][0]) == p, cert
    a_w = int(cert[0][1])
    fl = [(int(q), int(e)) for q, e in re.findall(r"\((\d+), (\d+)\)", cert[0][2])]
    assert math.prod(q ** e for q, e in fl) == p - 1, fl
    assert all(is_prime(q) for q, _ in fl), fl
    assert pow(a_w, p - 1, p) == 1
    assert all(pow(a_w, (p - 1) // q, p) != 1 for q, _ in fl)
    assert re.search(r"theorem prime_%d : Nat.Prime %d :=" % (p, p), src)
    assert re.search(r"\(p := %d\)[^⟨]*prime_%d ⟨" % (p, p), src), "cert lemma not given prime_p"
    print(f"[3] {p} is prime, {p}² = {p * p} in [{u}, {v}]; Pratt certificate (a = {a_w}, "
          f"p - 1 = {' · '.join(f'{q}^{e}' for q, e in fl)}): OK")

    facs = {m: factor(m) for m in range(u, v + 1)}
    for m in range(u, v + 1):
        assert math.prod(q ** e for q, e in facs[m].items()) == m, m
    tot = {}
    for m in range(u, v + 1):
        for q, e in facs[m].items():
            tot[q] = tot.get(q, 0) + e
    big = max(tot)
    assert 1 <= u <= v and 2 <= v
    assert big == p and tot[p] >= 2, (big, tot[big])
    for m in range(u, v + 1):
        assert all(is_prime(q) for q in facs[m])
    other = re.search(r"the largest other prime is\s+`(\d+)`", src)
    assert other and int(other.group(1)) == max(q for q in tot if q != p), "largest other prime"
    print(f"[4] rho + trial-division primality: largest prime of the product is {big}, exponent {tot[big]}; "
          f"largest other prime {other.group(1)}; LargestPrimeRepeated {u} {v} holds: OK")

    doc = src.split("-/", 1)[0]
    bullets = re.findall(r"\* `(\d+) = ([^`]+)`", doc)
    assert [int(m) for m, _ in bullets] == list(range(u, v + 1)), bullets
    for m, rhs in bullets:
        assert parse_doc_factorisation(rhs) == facs[int(m)], (m, rhs)
    print(f"[5] {len(bullets)} docstring factorisations match step 4: OK")
    if not a.no_log:
        def read_log(path, minlen):
            rows, done = [], []
            for line in open(path, encoding="utf-8"):
                d = re.search(r"done P0=(\d+) P1=(\d+) primes=\d+", line)
                if line.startswith("#"):
                    if d:
                        done.append((int(d.group(1)), int(d.group(2))))
                    continue
                if not line.strip():
                    continue
                m = re.fullmatch(r"p=(\d+) j=1 m=(\d+) u=(\d+) v=(\d+) len=(\d+)\n?", line)
                if not m:
                    ap.error(f"bad log line {line!r}")
                lp, lm, lu, lv, ll = map(int, m.groups())
                assert lm == lp * lp and lu <= lm <= lv and lv - lu == ll >= minlen, line
                rows.append((lp, lu, lv, ll))
            assert [r[0] for r in rows] == sorted(r[0] for r in rows), f"{path} not sorted by p"
            return rows, done
        rows, done = read_log(a.log, 16)
        done.sort()
        assert done and done[0][0] == 35 * 10 ** 8 and done[-1][1] == 4275 * 10 ** 6, done
        assert all(x[1] == y[0] for x, y in zip(done, done[1:])), done
        assert all(35 * 10 ** 8 <= r[0] <= 4275 * 10 ** 6 for r in rows)
        ge20 = [r for r in rows if r[3] >= 20]
        assert ge20, "no window with len >= 20 in the log"
        assert ge20[0] == (p, u, v, 20), ge20[0]
        assert max(r[3] for r in rows) == 20, "a window with len >= 21 in the log"
        doc_first = re.search(r"first window with\s+`v - u ≥ 20`\s+is this one,\s+at\s+`p = (\d+)`", src)
        assert doc_first and int(doc_first.group(1)) == p, "docstring first-window claim"
        assert re.search(r"no window with\s+`v - u ≥ 21`", src), "docstring no-21 claim"
        assert re.search(r"`3\.5·10⁹ ≤ p ≤ 4\.275·10⁹`", src), "docstring log range"
        rows19, done19 = read_log(a.log19, 16)
        done19.sort()
        assert done19[0][0] == 21 * 10 ** 8 and done19[-1][1] == 35 * 10 ** 8
        assert all(x[1] == y[0] for x, y in zip(done19, done19[1:])), done19
        assert rows19 and max(r[3] for r in rows19) == 19
        rows18, done18 = read_log(a.log18, 16)
        done18.sort()
        assert done18[0][0] == 4 * 10 ** 8 and done18[-1][1] == 21 * 10 ** 8
        assert all(x[1] == y[0] for x, y in zip(done18, done18[1:])), done18
        assert rows18 and max(r[3] for r in rows18) == 18
        rows17, done17 = read_log(a.log17, 15)
        done17.sort()
        assert done17[0][0] == 10 ** 8 and done17[-1][1] == 4 * 10 ** 8
        assert all(x[1] == y[0] for x, y in zip(done17, done17[1:])), done17
        assert rows17 and max(r[3] for r in rows17) == 17
        rows15, _ = read_log(a.log15, 12)
        assert rows15 and max(r[3] for r in rows15) == 15 and max(r[0] for r in rows15) <= 10 ** 8
        print(f"[6] logs: {len(rows)} windows (len >= 16) for 3.5*10^9 <= p <= 4.275*10^9 in {len(done)} gap-free "
              f"shards; first len >= 20 is the witness at p = {p}, none has len >= 21; ps_21e8_35e8.log "
              f"({len(done19)} gap-free shards) max len 19, ps_4e8_21e8.log ({len(done18)} gap-free shards) "
              f"max len 18, ps_1e8_4e8.log max len 17, ps_5e5_1e8.log max len 15: OK")
    print("ALL PASS")


if __name__ == "__main__":
    main()
