"""Exact arithmetic for the independent checks in VERIFY.md. Run with Python 3."""

from fractions import Fraction


def main():
    band_count = 16_384
    last_scale = 2 ** (12 + band_count - 1)
    container_factor = 32_768 * last_scale
    deletion_exponent = 64 * container_factor  # delta = 2^(-deletion_exponent)
    assert last_scale == 2**16_395
    assert container_factor == 2**16_410
    assert deletion_exponent == 2**16_416
    assert deletion_exponent > max(4, 4 + 16_395, 16_410)

    delta_max = Fraction(1, 16)
    target_deficit = Fraction(3, 4)
    min_density = (1 - target_deficit * delta_max) / (1 + delta_max)
    assert min_density == Fraction(61, 68) > Fraction(4, 5)
    assert 1 + 2 * target_deficit + 1 < 4  # variance divided by delta * h^2

    width_ratio = Fraction(1, 2048)
    error = Fraction(1, 16)
    assert 4 * width_ratio * (1 + width_ratio) < error**2
    window_lo = Fraction(4, 5) * (1 - width_ratio) - error
    window_hi = Fraction(11, 10) * (1 + width_ratio) + error
    assert Fraction(1, 2) < window_lo < window_hi < 2

    # H = 4w. Divide the missing weight by 2w, then use delta <= w/M.
    height = 4
    weight = height - 2
    bulk = Fraction(height**2, weight) * (2 + height)
    remainder = Fraction(3 * height, weight)
    assert bulk == 48 < 128 and remainder == 6

    # Each band contributes X^2 / (128 w^2/M) - X ordered collisions.
    missing_per_point = Fraction(1, 2) - 2 * Fraction(1, 8)
    half_threshold = 8192
    per_band = missing_per_point**2 / 128 - Fraction(2, half_threshold)
    assert per_band == Fraction(1, 4096)
    assert band_count * per_band == 4 > 2
    assert container_factor - 2 * half_threshold * last_scale == 16_384 * last_scale
    weighted_lower_square = Fraction(23, 50) ** 2  # Phal–Gemini Lemma 4.3
    assert weighted_lower_square - Fraction(1, 5) == Fraction(29, 2500)
    assert weighted_lower_square - Fraction(2, 5) == -Fraction(471, 2500)

    sampling_power = Fraction(1, 12)
    disjoint_triples = Fraction(1, 3) / (3 * (1 + 2))
    detection_power = Fraction(1, 2) - 3 * sampling_power
    seed_power = Fraction(1, 2) - sampling_power
    assert disjoint_triples == Fraction(1, 27)
    assert detection_power == Fraction(1, 4) and seed_power == Fraction(5, 12)

    drop = Fraction(1, 16)
    typical_deletions = Fraction(7, 8)
    assert 3 - 64 * drop == -1  # log2 probability in units of K delta sqrt(M)
    assert 1 - target_deficit * delta_max - typical_deletions == Fraction(5, 64) > drop
    assert typical_deletions - drop - target_deficit == Fraction(1, 16)

    # Compare the squares, then multiply the two lower bounds in the last step.
    slope = Fraction(9, 16)
    saving = Fraction(1, 8)
    square_margin = 2 * slope - 1 - (1 + slope**2) * delta_max
    linear_margin = target_deficit - slope - saving
    assert square_margin == Fraction(175, 4096) > 0
    assert linear_margin == Fraction(1, 16) and slope * saving == Fraction(9, 128)

    print(f"Window densities between {window_lo} and {window_hi}")
    print(f"Missing differences bounded by {bulk} w^2/M + {remainder} k")
    print(f"Per-band collision coefficient {per_band}, sum {band_count * per_band}")
    print(f"Detection power {detection_power}, seed power {seed_power}")
    print(f"Final square margin >= {square_margin} delta")
    exponent_power = deletion_exponent.bit_length() - 1
    saving_shift = saving.denominator.bit_length() - 1
    print(f"K = 2^{container_factor.bit_length() - 1}, delta = 2^(-(2^{exponent_power}))")
    print(f"epsilon = delta/{saving.denominator} = 2^(-(2^{exponent_power} + {saving_shift}))")


if __name__ == "__main__":
    main()
