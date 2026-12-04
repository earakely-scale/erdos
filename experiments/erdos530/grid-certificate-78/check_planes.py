"""Cross-check the compressed row by producing ordinary charges for inequality (3)."""

import json
from fractions import Fraction
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.linalg import cho_solve_banded, cholesky_banded


HERE = Path(__file__).resolve().parent
prior = run_path(str(HERE.parent / "upper-smaller-k2" / "verify.py"))
UNIT = 2**24


def main():
    groups = json.loads((HERE / "row.json").read_text(encoding="ascii"))
    # Lower diagonals of 6000 G, used only to propose a charge vector.
    bands = np.zeros((120, 769))
    for d in range(120):
        bands[d, :769 - d] = 7 * (120 - d)
    bands[0] += 43200
    chol = cholesky_banded(bands, lower=True)
    count = next_center = 0
    least = None
    den = 100000 * 6000 * UNIT**2
    for group in groups:
        first, last = group["centers"]
        if first != next_center or not first <= last <= 384:
            raise ValueError("incomplete center partition")
        next_center = last + 1
        witnesses = []
        for w in group["witnesses"]:
            heights = np.repeat(np.asarray(w["boxes"], dtype=float), 8)
            broad = 7 * np.convolve(heights, np.ones(120), mode="valid") / 1024
            witnesses.append((broad, w["level"] / 1024))
        for i in range(first, last + 1):
            center = prior["Center"](32, i)
            for name, direction in (("left", -1), ("right", 1)):
                lo = 0
                for hi, index in group[name]:
                    if not lo <= hi <= 217 or not 0 <= index < len(witnesses):
                        raise ValueError("invalid peak interval")
                    z = center.block_scores(direction, lo, hi)
                    broad, level = witnesses[index]
                    rhs = np.maximum(broad, level - (6000 / UNIT) * z)
                    a = cho_solve_banded((chol, True), rhs, check_finite=False)
                    charges = np.rint(UNIT * a).astype(np.int64)

                    # From here every quantity is an integer. This is the original
                    # full 769-node minimum and energy, with the actual center's f_i.
                    prior["check_size"](charges)
                    product = prior["gram_numerator"](charges)
                    lower = int((product + 6000 * z).min())
                    energy = sum(c * p for c, p in zip(charges.tolist(), product.tolist()))
                    num = 2 * 3099999 * UNIT * lower - 100000 * energy
                    if lower <= 0 or 1000 * num <= 32015 * den:
                        raise ValueError(f"ordinary plane failed at {(i, name, lo, hi)}")
                    if least is None or num < least[0]:
                        least = num, (i, name, lo, hi)
                    lo = hi + 1
                    count += 1
                if lo != 218:
                    raise ValueError("incomplete peak partition")
    if next_center != 385:
        raise ValueError("missing centers")
    print(f"{count} ordinary charge vectors passed (3) in exact integers")
    print(f"least direct bound {Fraction(least[0], den)}, at {least[1]}")


if __name__ == "__main__":
    main()
