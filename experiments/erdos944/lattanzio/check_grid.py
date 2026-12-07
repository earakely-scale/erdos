"""Count the nonclose pairs in every five-subset of six small cyclic grids."""

from itertools import combinations, product
from math import comb


def check_grid(a, b):
    n = 4 * a * b + 1
    stride = 2 * a
    king = {(i + stride * j) % n for i, j in product(range(-1, 2), repeat=2)}
    if len(king) != 9:
        raise ValueError("two king offsets coincide")

    far = set(range(n)) - king
    square = (0, 1, stride, stride + 1)
    if any((v - u) % n in far for u, v in combinations(square, 2)):
        raise ValueError("a unit square has a nonclose pair")

    if (a, b) == (2, 2):
        # Multiplication by two identifies C17(1,3,4,5) with the grid complement.
        circulant = {sign * d % n for sign in (-1, 1) for d in (1, 3, 4, 5)}
        if {(2 * d) % n for d in circulant} != far:
            raise ValueError("incorrect 17-vertex circulant")

    histogram = [0] * 11
    for vertices in combinations(range(n), 5):
        edges = sum((v - u) % n in far for u, v in combinations(vertices, 2))
        histogram[edges] += 1
    if sum(histogram) != comb(n, 5) or histogram[:2] != [0, 0] or histogram[2] == 0:
        raise ValueError(f"wrong minimum edge count at a={a}, b={b}: {histogram}")
    print(f"a={a}, b={b}, n={n}: {sum(histogram)} five-subsets, "
          f"minimum 2 edges, attained {histogram[2]} times")


if __name__ == "__main__":
    for a, b in ((2, 2), (2, 3), (3, 2), (3, 3), (2, 5), (4, 3)):
        check_grid(a, b)
