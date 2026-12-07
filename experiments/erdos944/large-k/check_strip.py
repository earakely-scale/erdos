"""Independent finite checks for the integer-strip lemma."""

from itertools import combinations
from math import comb


def short_offsets(side: int) -> set[int]:
    digits = range(1 - side, side)
    return {i + 2 * side * j for i in digits for j in digits}


def check_offsets() -> None:
    for side in range(2, 33):
        radius = (2 * side + 1) * (side - 1)
        offsets = short_offsets(side)
        assert offsets == {
            d for d in range(-radius, radius + 1) if d % (2 * side) != side
        }
    print("Integer short-displacement formula verified for sides 2 through 32.")


def check_window(side: int, size: int) -> None:
    labels = range(size)
    near = short_offsets(side)
    far = {(x, y) for x, y in combinations(labels, 2) if y - x not in near}
    minimum = comb(side**2 + 1, 2) + 1
    minimizers = 0
    total = 0
    for subset in combinations(labels, side**2 + 1):
        count = sum(edge in far for edge in combinations(subset, 2))
        total += 1
        if count < minimum:
            minimum, minimizers = count, 1
        elif count == minimum:
            minimizers += 1
    assert total == comb(size, side**2 + 1) and minimum == side
    print(f"s={side} window=0..{size - 1} sets={total} min={minimum} minimizers={minimizers}")


if __name__ == "__main__":
    check_offsets()
    check_window(2, 14)
    check_window(3, 18)
