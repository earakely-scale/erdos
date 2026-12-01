"""Verify a Lam–Turyn certificate log using the accepted linear recurrence."""
import argparse
import re
from math import gcd

from sympy import divisors, factorint, isprime

from obstruct import G_mod, self_conjugate, val, vp_psi


def strip_prime_power(n, p):
    return n // p**val(n, p)


def primitive_trace(u, t, p):
    return G_mod(u, t, p) == 0 and all(
        G_mod(u // q, t, p) != 0 for q in factorint(u)
    )


def verify_certificate(k, n, g, kind, w, u, p, v, bound):
    assert 1 < w <= n and n % w == 0
    assert u == w // gcd(w, g)
    assert 2 <= p <= bound and isprime(p) and v > 0 and v % 2 == 1
    if kind == "U":
        assert self_conjugate(p, w)
        value = val(k - 3, p) if u == 1 else vp_psi(u, k - 1, p, L=v + 1)
        # Here p is unramified and a primitive trace rules out p-divisibility
        # of all proper-divisor G_e, so precision v+1 suffices.
        assert value == v
    else:
        w0 = strip_prime_power(w, p)
        r = strip_prime_power(u, p)
        assert u != r and r > 1 and self_conjugate(p, w0)
        assert p % r == r - 1 and primitive_trace(r, k - 1, p)
        assert v == (w // w0) // (u // r)


def verify(log):
    header = re.fullmatch(r"prime_bound=(\d+) k_min=(\d+) k_max=(\d+)", next(log).strip())
    bound, k_min, k_max = map(int, header.groups())
    unramified = []
    lam_only = []
    certificates = 0
    ramified_preconditions = 0
    for k in range(k_min, k_max + 1):
        n = k * (k - 1) + 3
        row, raw_entries = next(log).strip().split(" | ")
        classes = divisors(n)[:-1]
        entries = raw_entries.split()
        assert len(entries) == len(classes)
        kinds = []
        for g, entry in zip(classes, entries):
            match = re.fullmatch(
                r"g=(\d+):(U|R|OPEN)(?::w=(\d+),u=(\d+),p=(\d+),v=(\d+))?", entry
            )
            logged_g, kind, *details = match.groups()
            assert int(logged_g) == g
            if kind == "OPEN":
                assert details == [None] * 4
            else:
                verify_certificate(k, n, g, kind, *map(int, details), bound)
                certificates += 1
            kinds.append(kind)
        status = "OPEN"
        if "OPEN" not in kinds:
            if "R" in kinds:
                status = "LAM"
                lam_only.append(k)
            else:
                status = "UNRAMIFIED"
                unramified.append(k)
        assert row == f"k={k} n={n} {status}"

        # Every ramified obstruction requires such a pair (p,r). This audit
        # tests it independently of whether an unramified certificate was found.
        for p in factorint(n):
            if p <= bound:
                for r in divisors(gcd(n, p + 1))[1:]:
                    ramified_preconditions += primitive_trace(r, k - 1, p)

    expected = (
        f"unramified_count={len(unramified)} lam_additional_count={len(lam_only)} "
        f"total_count={len(unramified) + len(lam_only)}",
        "excluded_k=" + ",".join(map(str, sorted(unramified + lam_only))),
        "lam_additional_k=" + ",".join(map(str, lam_only)),
    )
    assert tuple(line.strip() for line in log) == expected
    print(f"Verified {certificates} certificates across {k_max - k_min + 1} values of k.")
    print(f"Ramified trace preconditions met by {ramified_preconditions} triples (k,p,r).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=argparse.FileType())
    verify(parser.parse_args().log)
