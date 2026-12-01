"""Print cyclic and ordinary rulers to use as search seeds."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "erdos30" / "b3_slack"))
from constructions import bose, ruzsa, singer


def binary_field_powers(degree, polynomial):
    """Enumerate powers of x by multiplication modulo a binary polynomial."""
    order = (1 << degree) - 1
    value = 1
    powers = []
    for _ in range(order):
        powers.append(value)
        value <<= 1
        if value > order:
            value ^= polynomial
    if value != 1 or len(set(powers)) != order:
        raise ValueError("x does not generate the field")
    return powers


def binary_singer():
    powers = binary_field_powers(12, 0x1053)
    period = 273
    return period, [i for i in range(period)
                    if powers[i] ^ powers[16*i % 4095] ^ powers[256*i % 4095] == 0]


def binary_bose():
    powers = binary_field_powers(8, 0x11d)
    translates = {2 ^ powers[i] for i in range(0, 255, 17)} | {2}
    return 255, [i for i, value in enumerate(powers) if value in translates]


def main():
    # The 16- to 20-mark ordinary rulers appear in Dimitromanolakis, Table 2.2.
    ordinary = (
        [0, 1, 4, 11, 26, 32, 56, 68, 76, 115, 117, 134, 150, 163, 168, 177],
        [0, 5, 7, 17, 52, 56, 67, 80, 81, 100, 122, 138, 159, 165, 168, 191, 199],
        [0, 2, 10, 22, 53, 56, 82, 83, 89, 98, 130, 148, 153, 167, 188, 192, 205, 216],
        [0, 4, 13, 15, 42, 56, 59, 77, 93, 116, 126, 138, 146, 174, 214, 221, 240, 245, 246],
        [0, 24, 30, 43, 55, 71, 75, 89, 104, 125, 127, 162, 167, 189,
         206, 215, 272, 275, 282, 283],
    )
    cyclic = [binary_bose(), binary_singer()]
    for p in (17, 19):
        cyclic.extend((bose(p), ruzsa(p), singer(p)))
    for period, marks in cyclic:
        differences = {(a-b) % period for a in marks for b in marks if a != b}
        if len(marks) < 16 or len(differences) != len(marks) * (len(marks)-1):
            raise ValueError(f"invalid cyclic seed at modulus {period}")
        print(period, len(marks), *marks)
    for marks in ordinary:
        differences = {b-a for i, a in enumerate(marks) for b in marks[i+1:]}
        if min(differences) <= 0 or len(differences) != len(marks) * (len(marks)-1) // 2:
            raise ValueError(f"invalid ordinary seed with {len(marks)} marks")
        print(0, len(marks), *marks)


if __name__ == "__main__":
    main()
