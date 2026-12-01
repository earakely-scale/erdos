"""Bounded exact Lam–Turyn obstruction. Run from the repository root.

python3 experiments/nearperfect/lam_obstruct.py 6 1000 10000000
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt

from sympy import divisors, factorint, totient

from obstruct import psi_exact, self_conjugate, val


def prime_sieve(bound):
    prime = bytearray(b"\x01") * (bound + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(bound) + 1):
        if prime[p]:
            start = p * p
            prime[start::p] = bytes((bound - start) // p + 1)
    return prime


def lucas(e, t, modulus):
    """Return S_e(t) mod modulus by tracking S_j and S_{j+1}."""
    left, right = 2 % modulus, t % modulus
    for bit in bin(e)[2:]:
        mixed = (left * right - t) % modulus
        if bit == "0":
            left, right = (left * left - 2) % modulus, mixed
        else:
            left, right = mixed, (right * right - 2) % modulus
    return left


def has_primitive_trace(u, t, p, prime_divisors):
    """Test for a root of X²-tX+1 of order exactly u, with p ∤ u, u > 1."""
    return (
        lucas(u, t, p) == 2 % p
        and all(lucas(u // q, t, p) != 2 % p for q in prime_divisors)
    )


def trace_valuation(u, t, p):
    """v_p(Psi_u(t)), given a primitive u-trace and p ∤ u."""
    # G_u(t)^2 (t-2) = S_u(t)-2. The proper-divisor factors of G_u
    # and the integer t-2 are p-units by the primitive trace test.
    precision = 2
    while True:
        modulus = p**precision
        residue = (lucas(u, t, modulus) - 2) % modulus
        if residue:
            valuation = val(residue, p)
            assert valuation % 2 == 0
            return valuation // 2
        precision *= 2


def p_free_part(n, p):
    while n % p == 0:
        n //= p
    return n


def search(k_min, k_max, bound):
    prime = prime_sieve(bound)

    @lru_cache(maxsize=128)
    def progression(u):
        return tuple(p for p in range(u - 1, bound + 1, u) if prime[p])

    @lru_cache(maxsize=4096)
    def prime_divisors(u):
        return tuple(sorted(factorint(u)))

    for k in range(k_min, k_max + 1):
        n = k * (k - 1) + 3
        t = k - 1
        moduli = divisors(n)[1:]
        classes = [1, *moduli[:-1]]
        primes_of_n = [p for p in prime_divisors(n) if p <= bound]

        @lru_cache(maxsize=None)
        def unramified_candidates(u):
            if u == 1:
                factors = factorint(k - 3).items()
                return sorted((p, v) for p, v in factors if p <= bound and v % 2)
            # Exact factorization of small norms is a shortcut for the same
            # bounded prime search. SymPy's primality test is deterministic
            # below 2**64.
            degree = totient(u) // 2
            if degree < 64 and (t + 2) ** degree < 2**64:
                return sorted(
                    (p, v) for p, v in factorint(psi_exact(u, t)).items()
                    if p <= bound and p % u == u - 1 and v % 2
                )
            factors_of_u = prime_divisors(u)
            candidates = []
            for p in progression(u):
                if has_primitive_trace(u, t, p, factors_of_u):
                    v = trace_valuation(u, t, p)
                    if v % 2:
                        candidates.append((p, v))
            return candidates

        @lru_cache(maxsize=None)
        def unramified(w, u):
            for p, v in unramified_candidates(u):
                if self_conjugate(p, w):
                    return w, u, p, v
            return None

        @lru_cache(maxsize=None)
        def ramified(w, u):
            for p in primes_of_n:
                if w % p or u % p:
                    continue
                r = p_free_part(u, p)
                if r == 1 or p % r != r - 1:
                    continue
                w0 = p_free_part(w, p)
                if (has_primitive_trace(r, t, p, prime_divisors(r))
                        and self_conjugate(p, w0)):
                    # This is the local valuation at a prime above p
                    # where the trace reduces to t.
                    return w, u, p, (w // w0) // (u // r)
            return None

        entries = []
        for g in classes:
            pairs = [(w, w // gcd(w, g)) for w in moduli]
            cert = next((c for w, u in pairs if (c := unramified(w, u))), None)
            if cert:
                entries.append((g, "U", cert))
                continue
            cert = next((c for w, u in pairs if (c := ramified(w, u))), None)
            entries.append((g, "R" if cert else "OPEN", cert))
        yield k, n, entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k_min", type=int)
    parser.add_argument("k_max", type=int)
    parser.add_argument("bound", type=int, help="inclusive bound on all candidate primes")
    args = parser.parse_args()
    if not (4 <= args.k_min <= args.k_max and args.bound >= 2):
        parser.error("require 4 <= k_min <= k_max and bound >= 2")

    print(f"prime_bound={args.bound} k_min={args.k_min} k_max={args.k_max}")
    baseline = []
    new = []
    for k, n, entries in search(args.k_min, args.k_max, args.bound):
        if all(kind == "U" for _, kind, _ in entries):
            status = "UNRAMIFIED"
            baseline.append(k)
        elif all(cert for _, _, cert in entries):
            status = "LAM"
            new.append(k)
        else:
            status = "OPEN"
        parts = [
            f"g={g}:{kind}" + (":w=%d,u=%d,p=%d,v=%d" % cert if cert else "")
            for g, kind, cert in entries
        ]
        print(f"k={k} n={n} {status} | " + " ".join(parts), flush=True)
    print(f"unramified_count={len(baseline)} lam_additional_count={len(new)} "
          f"total_count={len(baseline) + len(new)}")
    print("excluded_k=" + ",".join(map(str, sorted(baseline + new))))
    print("lam_additional_k=" + ",".join(map(str, new)))


if __name__ == "__main__":
    main()
