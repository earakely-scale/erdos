"""Independently verify every positive entry in the construction log."""
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import sys

TARGETS = set(range(267, 272)) | set(range(274, 355))
PUBLISHED = {288, 307, 313, 317, 318} | set(range(320, 355))


def verify(path):
    seen = set()
    positive = set()
    for number, line in enumerate(path.read_text().splitlines(), 1):
        entry = line.split()
        modulus = int(entry[0])
        if modulus not in TARGETS or modulus in seen:
            raise ValueError(f"unexpected or repeated modulus on line {number}")
        seen.add(modulus)
        if entry[1:] == ["unresolved"]:
            continue
        marks = list(map(int, entry[1:]))
        if len(marks) != 16 or len(set(marks)) != 16:
            raise ValueError(f"expected 16 distinct marks for {modulus}")
        if any(mark < 0 or mark >= modulus for mark in marks):
            raise ValueError(f"mark out of range for {modulus}")
        differences = {(a-b) % modulus for a, b in permutations(marks, 2)}
        sums = {(a+b) % modulus for a, b in combinations_with_replacement(marks, 2)}
        if len(differences) != 240 or 0 in differences or len(sums) != 136:
            raise ValueError(f"invalid witness for {modulus}")
        positive.add(modulus)

    if seen != TARGETS:
        raise ValueError(f"missing moduli {sorted(TARGETS - seen)}")
    if PUBLISHED - positive:
        raise ValueError(f"missing published witnesses {sorted(PUBLISHED - positive)}")
    print(f"Verified {len(positive)} witnesses by directed differences and unordered sums.")
    print("Positive cases outside Davydov et al. Table 6.1:", *sorted(positive - PUBLISHED))
    print("Unresolved by the construction search:", *sorted(TARGETS - positive))


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("results.log")
    verify(path)
