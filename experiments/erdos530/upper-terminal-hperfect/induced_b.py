"""Check the two-sum, two-length placements in INDUCED_B.md."""
from induced import family, family_b, verify_induced


def realization(a, b):
    """Return sites in cover.family order, followed by the two sums and lengths."""
    assert 3 <= a <= b and a % 2 == b % 2 == 1
    m = (b - 1) // 2
    high = 2 * m * a + 2
    first_sum = high + (m + 1) * a
    sites = [high, (m + 1) * a, m * a, high + a]
    sites.extend(range(high + 1, high + a))
    sites.extend([a - 2, a - 1])
    for i in range(1, m):
        sites.extend([i * a, first_sum - i * a])
    return sites, [first_sum, first_sum + a], [m * a + 2, 1]


def main():
    new_cases = 0
    for a in range(3, 66, 2):
        for b in range(a, 66, 2):
            adj, _ = family(a, b)
            sites, sums, lengths = realization(a, b)
            assert len(sites) == len(adj) == a + b + 2 and min(sites) >= 1
            assert len(set(sums)) == len(set(lengths)) == 2
            verify_induced(adj, sites, sums, lengths)
            if a == 3:
                assert (sites, sums, lengths) == family_b((b - 1) // 2)
            else:
                new_cases += 1
            if (a, b) == (5, 15):
                print(f"F(5,15) sites {sites}")
                print(f"sums {sums}, lengths {lengths}, edges {sum(x.bit_count() for x in adj) // 2}")
    assert new_cases == 496
    print(f"All {new_cases} odd pairs 5 <= a <= b <= 65 passed full induced edge equality.")
    print("All 32 boundary cases a = 3 matched family_b and passed full induced edge equality.")


if __name__ == "__main__":
    main()
