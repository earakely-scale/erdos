"""Verify the three-length realizations of F(a,b) in INDUCED5.md."""
from cover import family
from induced import family_a, verify_induced


def path_interior(offsets, layers, step):
    """Follow the first column, cross the last layer, return on the last column."""
    return (
        [offsets[0] + step * j for j in range(1, layers + 1)]
        + [r + step * layers for r in offsets[1:-1]]
        + [offsets[-1] + step * j for j in range(layers, 0, -1)]
    )


def realization(a, b):
    """Sites in cover.family vertex order, and the three allowed lengths."""
    assert 3 <= a <= b and a % 2 == b % 2 == 1
    # Small cases from induced.log and induced.family_a.
    if (a, b) == (3, 3):
        return [10, 9, 7, 8, 13, 16, 1, 4], [1, 3, 8]
    if a == 3 and b in (5, 7):
        sites, _, lengths = family_a((b - 1) // 2)
        return sites, lengths
    if (a, b) == (5, 5):
        return [11, 13, 17, 15, 5, 3, 1, 8, 20, 27, 25, 23], [2, 6, 7]

    upper = path_interior((1, 2, 3, 4), (a - 3) // 2, 13)
    lower = path_interior((0, -1, 3, 7, 6, 5), (b - 5) // 2, -13)
    sites = [1, 0, 5, 4] + upper + lower
    shift = 1 - min(sites)
    return [p + shift for p in sites], [1, 4, 13]


def main():
    count = 0
    for a in range(3, 66, 2):
        for b in range(a, 66, 2):
            adj, _ = family(a, b)
            sites, lengths = realization(a, b)
            assert len(sites) == len(adj) and min(sites) >= 1
            assert len(set(lengths)) == 3
            verify_induced(adj, sites, [], lengths)
            count += 1
            if (a, b) == (5, 13):
                print(f"F(5,13) sites {sites}")
                print(f"lengths {lengths}, vertices {len(adj)}, edges "
                      f"{sum(row.bit_count() for row in adj) // 2}")
    assert count == 528
    print(f"All {count} odd pairs 3 <= a <= b <= 65: full induced edge sets agree.")


if __name__ == "__main__":
    main()
