"""Exact checks for the fixed-cap counts E_k(B) of the base-five digits {0,1,3} (Erdős #28).

E_k(B) is the number of targets n < 5^k with R(n) <= B, where R(n) counts ordered pairs
(x, y) of numbers whose base-five digits all lie in {0,1,3} and x + y = n.
Only the standard library is used; all arithmetic is exact.
"""

from fractions import Fraction
from math import comb, factorial

DIGITS = (0, 1, 3)
RADIX = 5
CAPS = (1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 31, 32)
DIRECT_MAX = 7       # ordered digit-word pairs are enumerated for k = 0..DIRECT_MAX
BRUTE_MAX = 4        # targets below 5^BRUTE_MAX are also checked against all splits x + y
BOUND_MAX = 160      # the remainder bound and both identities are checked for k = 0..BOUND_MAX
STRETCH_MAX = 40     # stretch counts are tracked for lengths 0..STRETCH_MAX
LONG_K = (10, 40, 160, 640)


def level(cap):
    """floor(log2 cap) for cap >= 1."""
    return cap.bit_length() - 1


# ---------------------------------------------------------------- direct enumeration

def digit_words(k):
    words = [0]
    for i in range(k):
        words = [w + d * RADIX**i for w in words for d in DIGITS]
    return words


def direct_reps(k):
    """R(n) for n < 5^k from all ordered pairs of k-digit words over {0,1,3}."""
    q = RADIX**k
    words = digit_words(k)
    reps = [0] * (2 * q)
    for x in words:
        for y in words:
            reps[x + y] += 1
    return reps[:q]


def in_family(x):
    while x:
        if x % RADIX not in DIGITS:
            return False
        x //= RADIX
    return True


def brute_reps(k):
    """R(n) for n < 5^k by testing every split n = x + (n - x)."""
    q = RADIX**k
    member = [in_family(x) for x in range(q)]
    return [sum(1 for x in range(n + 1) if member[x] and member[n - x]) for n in range(q)]


# ---------------------------------------------------------------- capped carry recurrence

STEPS = (
    lambda a, b: (a, 2 * b),
    lambda a, b: (2 * a + b, a),
    lambda a, b: (a + 2 * b, b),
    lambda a, b: (2 * a + b, 0),
    lambda a, b: (2 * a + 2 * b, 0),
)


def capped_counts(kmax, cap):
    """E_k(cap) for k = 0..kmax. Both coordinates saturate at cap + 1; every transition
    coordinate has coefficient >= 1 on each input it uses, so saturation is exact."""
    top = cap + 1
    states = {(1, 0): 1}
    out = []
    for _ in range(kmax + 1):
        out.append(sum(c for (a, _b), c in states.items() if a <= cap))
        new = {}
        for (a, b), c in states.items():
            for step in STEPS:
                a2, b2 = step(a, b)
                key = (min(a2, top), min(b2, top))
                new[key] = new.get(key, 0) + c
        states = new
    return out


# ---------------------------------------------------------------- paper quantities

def main_term(k, l):
    return 2**k * sum(comb(k, j) for j in range(l + 1))


def upper_majorant(k, l):
    return sum(comb(k, j) * 3**j * 2**(k - j) for j in range(min(k, l) + 1))


def stretch_constant(cap):
    """G(cap): multisets of powers of two with sum at most floor(cap/2) - 1."""
    m = cap // 2 - 1
    if m < 0:
        return 0
    ways = [1] + [0] * m
    power = 1
    while power <= m:
        for s in range(power, m + 1):
            ways[s] += ways[s - power]
        power *= 2
    return sum(ways)


def binary_partitions(n):
    """b(0..n): b(2m+1) = b(2m) and b(2m) = b(2m-1) + b(m)."""
    b = [1]
    for i in range(1, n + 1):
        b.append(b[i - 1] if i % 2 else b[i - 1] + b[i // 2])
    return b


def stretch_counts(hmax, cap):
    """For h = 0..hmax, the {0,2}-words of length h that keep the ordinary count <= cap
    when read from the column (a, c) = (2, 1), right after a first digit 1 with no
    earlier 3 or 4. Words are tracked individually while they stay under the cap."""
    live = [(2, 1)] if 2 <= cap else []
    out = []
    for _ in range(hmax + 1):
        out.append(len(live))
        live = [s for a, b in live for s in ((a, 2 * b), (a + 2 * b, b)) if s[0] <= cap]
    return out


def decimal(x, places=6):
    scaled = (x * 10**places).numerator * 2 // (x * 10**places).denominator
    scaled = (scaled + 1) // 2
    s = str(scaled).rjust(places + 1, "0")
    return s[:-places] + "." + s[-places:]


# ---------------------------------------------------------------- checks

def main():
    # 1. Direct enumeration against the capped recurrence.
    capped = {cap: capped_counts(BOUND_MAX, cap) for cap in CAPS}
    pairs = 0
    targets = 0
    for k in range(DIRECT_MAX + 1):
        reps = direct_reps(k)
        pairs += 3**(2 * k)
        targets += len(reps)
        assert min(reps) >= 1
        if k <= BRUTE_MAX:
            assert reps == brute_reps(k)
        for cap in CAPS:
            direct = sum(1 for r in reps if r <= cap)
            assert direct == capped[cap][k], (k, cap)
    print(f"Direct ordered pairs, k = 0..{DIRECT_MAX}: {targets} targets, {pairs} pairs, "
          f"every R(n) >= 1.")
    print(f"Split-by-split recount of R(n) agrees for n < 5^{BRUTE_MAX}.")
    print(f"Capped carry recurrence = direct count for caps {', '.join(map(str, CAPS))}.")
    rows = [tuple(capped[cap][k] for cap in (1, 2, 4)) for k in range(4)]
    print("Counts at caps 1, 2, 4 for k = 0..3:", " ".join(str(r).replace(" ", "") for r in rows))

    # 2. The identities for caps 1, 2 and 3.
    for k in range(BOUND_MAX + 1):
        assert capped[1][k] == 2**k
        assert capped[2][k] == (k + 2) * 2**k - 1
        assert capped[3][k] == capped[2][k]
    print(f"E_k(1) = 2^k and E_k(3) = E_k(2) = (k+2)2^k - 1 for k = 0..{BOUND_MAX}.")

    # 3. The stretch constant G(B).
    parts = []
    for cap in CAPS[1:]:
        g = stretch_constant(cap)
        counts = stretch_counts(STRETCH_MAX, cap)
        assert all(c <= g for c in counts) and counts == sorted(counts)
        assert counts[-1] == g and counts[max(cap // 2 - 1, 0)] == g
        assert g == binary_partitions(2 * (cap // 2 - 1))[-1]
        if cap >= 4:
            lg = level(cap)
            assert g <= (cap // 2)**lg
        parts.append(f"{cap}:{g}")
    print(f"Stretches after a first 1: counts reach G(B) = b(2 floor(B/2) - 2) by length "
          f"floor(B/2) - 1 and stay there through {STRETCH_MAX}.")
    print("G(B) for B = " + " ".join(parts))

    # 4. Main term, remainder bound and the binomial sandwich.
    # For l >= k the full binomial sum counts all 5**k words.
    assert upper_majorant(23, 36) == 5**23
    for cap in CAPS:
        l = level(cap)
        g = stretch_constant(cap)
        worst = Fraction(0)
        for k in range(len(capped[cap])):
            e = capped[cap][k]
            main_k = main_term(k, l)
            rem = e - main_k
            assert 0 <= rem and e <= upper_majorant(k, l)
            if l == 0:
                assert rem == 0
                continue
            # rem <= l * G * (3/2)^(l-1) * 2^k * (k+1)^(l-1), cleared of denominators
            assert rem * 2**(l - 1) <= l * g * 3**(l - 1) * 2**k * (k + 1)**(l - 1)
            worst = max(worst, Fraction(rem, 2**k * (k + 1)**(l - 1)))
        if l:
            const = l * g * Fraction(3, 2)**(l - 1)
            print(f"B = {cap}: l = {l}, G = {g}, K = {decimal(const, 2)}, "
                  f"max_k R/(2^k (k+1)^(l-1)) = {decimal(worst, 4)} (k <= {len(capped[cap]) - 1})")
        else:
            print(f"B = {cap}: l = 0, remainder 0 (k <= {len(capped[cap]) - 1})")
    print("Binomial sandwich 2^k sum C(k,j) <= E_k(B) <= sum C(k,j) 3^j 2^(k-j) holds throughout.")

    # 5. Normalized leading terms at longer k.
    for cap in (2, 4, 8, 16):
        l = level(cap)
        series = capped_counts(max(LONG_K), cap)
        cells = []
        for k in LONG_K:
            e = series[k]
            ratio = Fraction(e * factorial(l), 2**k * k**l)
            tail = Fraction(e - main_term(k, l), 2**k * k**(l - 1))
            cells.append(f"k={k}: {decimal(ratio)} / {decimal(tail, 4)}")
        print(f"B = {cap} (l = {l}), l! E/(2^k k^l) / R/(2^k k^(l-1)): " + "; ".join(cells))


if __name__ == "__main__":
    main()
