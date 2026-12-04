"""Audit the grouped scores against the published, independently decoded R = 32 table."""

import json
from fractions import Fraction
from pathlib import Path
from runpy import run_path

import numpy as np

HERE = Path(__file__).resolve().parent
reference = run_path(str(HERE.parent / "upper-smaller-k3" / "verify_k3.py"))
verify = run_path(str(HERE / "verify.py"))
N = 512
REPS = (0, 1, -12, 12, -24, 24, -40, 40, -56, 56, -80, 80)


def check_heights(entries):
    ref_table = reference["Table"](entries, N)
    ref_band = reference["band"]
    assert [ref_band(t) for t in REPS] == list(range(12))
    assert all(verify["band_index"](t) == ref_band(t) for t in range(-N, N+1))
    for b, low, high in verify["BANDS"]:
        assert all(ref_band(t) == b for t in range(low, high+1))
    heights = np.zeros((N+1, 12, N+1), dtype=np.int32)
    count = 0
    for entry in entries:
        row = verify["AllocationRow"](entry)
        for overlap in range(row.lo, row.hi+1):
            for b, t in enumerate(REPS):
                values = [ref_table.P(overlap, i, t) for i in range(overlap+1)]
                assert values == [row.height(overlap, i, t) for i in range(overlap+1)]
                heights[overlap, b, :overlap+1] = values
                count += len(values)
    print(f"{count} height numerators match verify_k3.Table.P (every pair and signed band)")
    return heights


def check_scores(data, entries, heights):
    unit = verify["POT_UNIT"]
    den = verify["KERNEL_DEN"]
    hden = reference["HEIGHT"]
    scale = reference["S"] * unit / (2*hden)
    ref_weights = [reference["W"](Fraction(t, 16)) for t in range(-N, N+1)]
    assert all(verify["kernel_num"](t) == ref_weights[N+t]*den for t in range(-N, N+1))
    count = full_count = 0
    for entry, blocks in zip(entries, data["rows"]):
        row = verify["AllocationRow"](entry)
        for a, b, c, d, _ in blocks:
            low, high = max(-111, -a), min(111, N-b)
            terms = sorted(row.coefficient_bounds(a, b, c, d, low, high))
            offsets = np.arange(low, high+1)
            assert [t for t, _ in terms] == offsets.tolist()
            bands = np.array([reference["band"](int(t)) for t in offsets])
            cells = [(l, i) for i in range(a, b+1)
                     for l in range(max(row.lo, i+c), min(row.hi, i+d)+1)]
            overlaps, centers = np.array(cells).T[:, :, None]
            j = centers + offsets
            own = heights[overlaps, bands, centers]
            partner = heights[overlaps, bands, np.maximum(0, overlaps-j)]
            actual = np.where(j > overlaps, 2*hden, hden+own-partner)
            lower = np.array([v for _, v in terms])
            assert np.all(lower >= 0) and np.all(lower <= actual)
            # Check the verifier's score floor also in the reference rational units.
            weight = np.array([verify["KERNEL"][111+t] for t in offsets])
            z = (2*6997*weight*lower) // (1000*den)
            factors = [scale*ref_weights[N+t] for t in offsets]
            mul = np.array([q.numerator for q in factors])
            div = np.array([q.denominator for q in factors])
            assert np.array_equal(z, mul*lower // div)
            assert np.all(z <= mul*actual // div)
            count += actual.size
        if row.hi == N:
            # Compare the actual averaged share at every full-overlap (i,j).
            cols = np.arange(N+1)
            for i in range(N+1):
                bands = np.array([reference["band"](int(j)-i) for j in cols])
                reflected = np.array([reference["band"](i-int(j)) for j in cols])
                forward = hden + heights[N, bands, i] - heights[N, bands, N-cols]
                reverse = hden + heights[N, reflected, N-i] - heights[N, reflected, cols]
                both = [row.share_num(N, i, j) + row.share_num(N, N-i, N-j) for j in range(N+1)]
                assert np.array_equal(both, forward + reverse)
                full_count += len(both)
    print(f"{count} block score lower bounds checked at individual placements and offsets")
    print(f"{full_count} full-overlap averaged shares match in units of 1/{4*hden}")


def check_witnesses(data):
    # Independent dense matrix multiplication against the sparse prefix-sum implementation.
    _, matrix, den = reference["grid"](32, reference["kernel"]())
    assert den == verify["KERNEL_DEN"]
    broad = matrix - np.eye(N+1, dtype=np.int64)*(4*den)
    u, c = verify["POT_UNIT"], verify["MASS_UNIT"]
    for record in data["witnesses"]:
        level, bins = record
        mass = np.r_[np.repeat(bins[:-1], 8), bins[-1]]
        # Every row of the nonnegative matrix has sum <= 16*den, mass[j] <= c.
        assert max(mass) <= c and 16*den*c < 2**63
        prod = broad @ mass
        x = [max(0, level - (int(v)*u) // (den*c)) for v in prod]
        norm = Fraction(sum(int(v)*int(w) for v, w in zip(mass, prod)), den*c*c)
        energy = 4*u*u*norm
        cost = -(-energy.numerator // energy.denominator)
        base = 8*3099999*u*level - 100000*(cost + sum(v*v for v in x))
        assert verify["prepare"](record) == (base, x)
    print(f"{len(data['witnesses'])} witness costs and node potentials match the dense grid matrix")


def expect_rejection(data, entries, message):
    try:
        verify["replay"](data, entries)
    except ValueError as error:
        if message not in str(error):
            raise
        print(f"rejected corruption: {error}")
    else:
        raise AssertionError("corrupt certificate passed")


def main():
    data = json.loads((HERE / "row.json").read_text())
    entries = json.loads(verify["TABLE"].read_text())
    heights = check_heights(entries)
    check_scores(data, entries, heights)
    check_witnesses(data)
    bad = data["witnesses"].copy()
    idx = data["rows"][0][0][-1]
    bad[idx] = [1, bad[idx][1]]    # well-typed positive level, arithmetically insufficient
    expect_rejection(dict(data, witnesses=bad), entries, "insufficient bound")
    missing = data["rows"].copy()
    missing[-1] = missing[-1][:-1]
    expect_rejection(dict(data, rows=missing), entries, "incomplete coverage")


if __name__ == "__main__":
    main()
