"""Generate two symmetric certificates from alternating ramp roots, then check
them using rational arithmetic. Requires mpmath for candidate generation only.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def candidate(m, scale):
    """Return integer rows approximating the real and imaginary factors."""
    import mpmath as mp

    # Multiplication of nearly cancelling factors needs extra precision.
    with mp.workdps(m + 40):
        factor = [mp.mpc(1)]
        for k in range(1, (m + 1) // 2):
            angle = 2j * mp.pi * k
            z = mp.exp(angle / m)
            for _ in range(80):
                residue = m * mp.log(z) + mp.log(m + 1 - m * z) - angle
                slope = m / z - m / (m + 1 - m * z)
                nxt = z - residue / slope
                if abs(nxt - z) < 100 * mp.eps:
                    z = nxt
                    break
                z = nxt
            else:
                raise ArithmeticError(f"ramp root {k} did not converge")
            if k % 2 == 0:
                z = z.conjugate()
            middle = -(z + 1 / z)
            updated = [mp.mpc(0)] * (len(factor) + 2)
            for j, coefficient in enumerate(factor):
                updated[j] += coefficient
                updated[j + 1] += middle * coefficient
                updated[j + 2] += coefficient
            factor = updated

        norm = abs(sum(factor))
        rows = []
        for part in (mp.re, mp.im):
            half = [int(mp.nint(scale * part(c) / norm)) for c in factor[: (m + 1) // 2]]
            rows.append(half + half[-2::-1])
        return rows


def certificate(rows, depth, scale):
    """Compute rational kernels, weights and finite profiles from integer rows.

    Profiles are rounded up and corrected by the exact autocorrelation error.
    The last boundary entries are raised to at least one for the unit extension.
    """
    m = len(rows[0])
    masses = [sum(row) for row in rows]
    total = sum(s * s for s in masses)
    weights = [Fraction(s * s, total) for s in masses]
    kernels = [[Fraction(x, s) for x in row] for s, row in zip(masses, rows)]

    ramp = list(range(m, 0, -1))
    ramp_mass = sum(ramp)
    error = Fraction(0)
    for lag in range(m):
        combined = sum(
            x * y for row in rows for x, y in zip(row, row[lag:])
        )
        original = sum(x * y for x, y in zip(ramp, ramp[lag:]))
        difference = abs(Fraction(combined, total) - Fraction(original, ramp_mass**2))
        error += (1 if lag == 0 else 2) * difference

    # Integer lower bounds for the renewal sequence on a common scale.
    end = depth + m - 1
    u = [scale]
    rolling = scale
    for j in range(1, end):
        u.append(rolling // m)
        rolling += u[-1]
        if j >= m:
            rolling -= u[j - m]
    # An error of at most 1/scale per recurrence step accumulates by at most
    # end/scale. The multiplier mu_j = (m+1)/2*u_j is at most (m+1)/2.
    correction = (m + 1) * (error + Fraction(end, scale)) / 2
    profiles = []
    for row, mass in zip(rows, masses):
        profile = []
        for j in range(depth):
            numerator = sum(row[i] * u[j - i] for i in range(min(m, j + 1)))
            value = Fraction((m + 1) * numerator, 2 * scale * mass) + correction
            if j >= depth - m + 1:
                value = max(value, 1)
            profile.append(-(-value * scale // 1))
        profiles.append(profile)
    return kernels, weights, profiles


def verify(rows, depth, scale):
    """Check every finite covering inequality and compute a*b exactly."""
    m = len(rows[0])
    assert len(rows) == 2 and m >= 3 and m % 2 == 1
    for row in rows:
        assert len(row) == m and row == row[::-1]
        assert all(type(entry) is int and entry >= 0 for entry in row)
    assert all(sum(row) > 0 for row in rows)
    assert depth >= m and scale > 0
    kernels, weights, profiles = certificate(rows, depth, scale)
    assert all(min(profile) >= 0 for profile in profiles)
    masses = [sum(row) for row in rows]
    total = sum(s * s for s in masses)
    # The denominator of each covering sum is total * scale.
    extended = [p + [scale] * m for p in profiles]
    floor = min(
        sum(
            mass * sum(x * y for x, y in zip(row, profile[q:q + m]))
            for mass, row, profile in zip(masses, rows, extended)
        )
        for q in range(depth + 1)
    )
    assert floor >= total * scale, (m, Fraction(floor, total * scale))
    a = m * sum(w * sum(x * x for x in p) for w, p in zip(weights, kernels))
    b = 1 + Fraction(2, m) * (
        sum(w * Fraction(sum(x * x for x in p), scale**2) for w, p in zip(weights, profiles))
        - depth
    )
    return a * b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate integer candidates")
    args = parser.parse_args()
    data_path = Path(__file__).with_name("ramp_pair.json")
    scale = 10**24
    if args.generate:
        samples = [
            {"m": m, "depth": 16 * m, "rows": candidate(m, scale)}
            for m in (7, 15, 31, 63, 127, 255, 511, 1023)
        ]
    else:
        samples = json.loads(data_path.read_text())

    for sample in samples:
        m, depth, rows = sample["m"], sample["depth"], sample["rows"]
        assert m == len(rows[0])
        energy = verify(rows, depth, scale)
        ideal = Fraction(8, 9) + Fraction(2, 9 * m * (m + 1))
        assert energy <= ideal + Fraction(1, 10**12)
        if m == 1023:
            assert energy < Fraction("0.942809155") ** 2
        gap = m * m * (energy - Fraction(8, 9))
        # Round the printed upper bound up using integers.
        decimal_scale = 10**12
        upper = -(-energy * decimal_scale // 1)
        print(f"m={m:3d}  depth={depth:4d}  ab <= {upper // decimal_scale}."
              f"{upper % decimal_scale:012d}  m^2*(ab-8/9) = {float(gap):.8f}")
    if args.generate:
        data_path.write_text(json.dumps(samples, indent=2) + "\n")


if __name__ == "__main__":
    main()
