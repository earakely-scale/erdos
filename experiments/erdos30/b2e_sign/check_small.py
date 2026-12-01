"""Check the seven finite cases of Lemma 2 using rational arithmetic."""

from fractions import Fraction
from math import isqrt


def bounds(width):
    degree = (width - 1) // 2
    majorant = [Fraction(0)]
    for k in range(1, degree + 1):
        gap = width - 2 * k
        majorant.append(Fraction(8 * k, gap * isqrt(width * gap)))

    low_mass = sum(majorant[1 : degree // 2 + 1], Fraction(0))
    triangle_mass = sum(
        (
            majorant[k] * majorant[l]
            for k in range(1, degree + 1)
            for l in range(1, degree + 1 - k)
        ),
        Fraction(0),
    )
    return low_mass, triangle_mass


if __name__ == "__main__":
    for width in range(3, 17, 2):
        low_mass, triangle_mass = bounds(width)
        assert low_mass < 1, (width, low_mass)
        assert triangle_mass < 2, (width, triangle_mass)
        print(width, low_mass, triangle_mass)
