"""Integer certificate for the endpoint-weighted distance inequality in NOTES.md.

Run with Python 3 and NumPy. All proof decisions use integers or fractions.
"""

from fractions import Fraction as F

import numpy as np


MESH = 320
STRIDE = 4
SPAN = 186
EDGE = 82
CLIP = 79
A, B = 5, 11                      # narrow and broad weights, divided by A+B
DEN = (A + B) * SPAN**2
UNIT = 2**16
CAP = 10 * SPAN
BETA = F(243, 1000)
PRICE_UNIT = 2**24
EDGE_DEN = EDGE**2
LINEAR_PRICE_DEN = DEN * UNIT * EDGE_DEN // PRICE_UNIT
SQUARE_PRICE_DEN = 4 * A * DEN**2 * EDGE_DEN**2 // (MESH * (A + B) * PRICE_UNIT)


def kernel(distance):
    return A * SPAN**2 * (distance == 0) + B * np.maximum(SPAN - distance, 0)


def transfer(distance):
    return B * np.clip(SPAN - distance, 0, CLIP)


def box_sum(rows):
    prefix = np.zeros((len(rows), rows.shape[1] + 1), dtype=np.int64)
    np.cumsum(rows, axis=1, out=prefix[:, 1:])
    return prefix[:, SPAN:] - prefix[:, :-SPAN]


def potential(charges):
    padded = np.pad(charges, ((0, 0), (SPAN - 1, SPAN - 1)))
    return A * SPAN**2 * charges + B * box_sum(box_sum(padded))


# On a cell rounded to node j, the translated coordinate lies in
# [j+l,j+l+2] in mesh units. Represent the two endpoint envelopes by
# this short pulse and its reflection, translated to the other endpoint.
PULSE = np.minimum(EDGE, EDGE - np.arange(-2, EDGE, dtype=np.int64))**2


def pulse_sums(values, pulse):
    return np.convolve(values, pulse), np.convolve(values, pulse[::-1])


def shift_price(weights, charges, length):
    linear = pulse_sums(weights * charges, PULSE)
    square = pulse_sums(weights**2, PULSE**2)
    # Rounding each price up to units 2^-24 keeps the comparison integral.

    def price(linear_sum, square_sum):
        first = (linear_sum + LINEAR_PRICE_DEN - 1) // LINEAR_PRICE_DEN
        second = (square_sum + SQUARE_PRICE_DEN - 1) // SQUARE_PRICE_DEN
        return int((first + second).max())

    upper = max(price(linear[0], square[0]), price(linear[1], square[1]))
    shift = length + 3 - len(PULSE)
    if shift < len(linear[0]):
        upper = max(upper, price(linear[0][shift:] + linear[1][:-shift],
                                 square[0][shift:] + square[1][:-shift]))
    return F(upper, PRICE_UNIT)


def certify(length, blocks, cuts=()):
    nodes = np.arange(length + 1, dtype=np.int64)
    lo, hi = np.array(blocks, dtype=np.int64).T
    far = np.maximum(abs(nodes - lo[:, None]), abs(nodes - hi[:, None]))
    gain = np.maximum(0, EDGE - hi - 1)**2
    local_numerator = EDGE_DEN * kernel(far) + gain[:, None] * transfer(far)
    local = MESH * UNIT * local_numerator // (2 * EDGE_DEN)
    target = DEN * UNIT
    charges = np.full(far.shape, UNIT, dtype=np.int64)
    for _ in range(40):
        residual = target - potential(charges) - local
        charges = np.maximum(0, charges + (residual + DEN//2) // DEN)
        assert np.max(charges) <= 4 * UNIT
    for cut in cuts:
        charges[:, cut - 2*SPAN : cut + 2*SPAN + 1] = UNIT
    deficit = np.maximum(0, target - potential(charges) - local)
    diagonal = int(kernel(np.int64(0)))
    charges += (deficit + diagonal - 1) // diagonal
    assert np.max(charges) <= 4 * UNIT
    value = potential(charges)
    assert np.all(value + local >= target)
    for cut in cuts:
        assert len(blocks) == 1 and blocks[0][0] == blocks[0][1]
        assert np.all(charges[:, cut - SPAN : cut + SPAN + 1] == UNIT)
        assert np.all(far[:, cut - SPAN : cut + SPAN + 1] >= SPAN)
    products = value * charges
    # Each slice fits int64. Accumulate across slices with Python integers.
    energy = [0] * len(blocks)
    for start in range(0, length+1, 32):
        totals = products[:, start:start+32].sum(axis=1)
        energy = [previous + int(add) for previous, add in zip(energy, totals, strict=True)]

    # Upper envelope of the transfer kernel throughout each centre block.
    near = np.maximum(0, np.maximum(lo[:, None] - nodes, nodes - hi[:, None]))
    upper = transfer(near)
    gaps = []
    for row, (left, right) in enumerate(blocks):
        active = slice(max(0, left - SPAN + 1), min(length, right + SPAN - 1) + 1)
        weights = upper[row, active]
        penalty = shift_price(weights, charges[row, active], length)
        gaps.append(F(length, MESH) - F(int(energy[row]), MESH * DEN * UNIT**2) - penalty)
    return gaps


def check():
    # Check the integer convolution and the endpoint-envelope indexing directly.
    x = np.arange(2*SPAN + 3, dtype=np.int64)
    rows = np.array([x % 7, (3*x + 1) % 11])
    assert np.array_equal(potential(rows), rows @ kernel(abs(x[:, None] - x)))
    assert kernel(abs(np.arange(-SPAN, SPAN + 1))).sum() == DEN
    for n in (MESH, MESH + 1, 3*MESH):
        js = np.arange(-2, n+1)
        envelope = np.maximum(0, np.minimum(EDGE, EDGE - np.minimum(js, n-js-2)))**2
        assert np.array_equal(envelope[:len(PULSE)], PULSE)
        assert np.array_equal(envelope[-len(PULSE):], PULSE[::-1])
        assert not envelope[len(PULSE):-len(PULSE)].any()
        weights = ((17*js + 3)**2 % 101)[:MESH]
        charges = (js[:MESH] % 17 + 1)*UNIT//13
        linear = np.convolve(weights * charges, envelope)
        square = np.convolve(weights**2, envelope**2)
        true_cost = max(F(int(u), DEN*UNIT*EDGE_DEN)
                        + F(MESH*(A+B)*int(v), 4*A*DEN**2*EDGE_DEN**2)
                        for u, v in zip(linear, square, strict=True))
        assert true_cost <= shift_price(weights, charges, n) < true_cost + F(1, 10**5)

    # Signed 64-bit arithmetic bounds for the proposals, witnesses and prices.
    nmax = 2*CAP+1
    assert (nmax+2*SPAN)*SPAN*4*UNIT < 2**63
    assert 32*DEN*(4*UNIT)**2 < 2**63
    assert MESH*UNIT*EDGE_DEN*2*int(kernel(np.int64(0))) < 2**63
    assert 8*DEN*UNIT + MESH*UNIT*int(kernel(np.int64(0))) < 2**63
    linear_max = 2*(EDGE+2)*EDGE_DEN*(B*CLIP)*(4*UNIT)
    square_max = 2*(EDGE+2)*EDGE_DEN**2*(B*CLIP)**2
    assert LINEAR_PRICE_DEN > 0 and SQUARE_PRICE_DEN > 0
    assert max(linear_max + LINEAR_PRICE_DEN, square_max + SQUARE_PRICE_DEN) < 2**63
    assert 2 + linear_max // LINEAR_PRICE_DEN + square_max // SQUARE_PRICE_DEN < 2**63
    assert 2*(EDGE+2) < MESH and CAP//2 > 2*SPAN+EDGE
    cases = witnesses = stretch = 0
    for n in range(MESH, 2*CAP+1):
        first, last = max(0, n-CAP), n//2
        if n % STRIDE == 0:
            cases += last - first + 1
        if n >= CAP:
            cuts = [first + CAP//2]
            if first == CAP:
                cuts.append(first - CAP//2)
            gap, = certify(n, [(first, first)], cuts)
            assert gap >= BETA, (n, first, float(gap))
            first += 1
            witnesses += 1
            stretch += 1
        if n % STRIDE:
            continue
        width = 32
        blocks = [(i, min(last, i+width-1)) for i in range(first, last+1, width)]
        while blocks:
            gaps = certify(n, blocks)
            children = []
            for (left, right), gap in zip(blocks, gaps, strict=True):
                if gap >= BETA:
                    witnesses += 1
                else:
                    assert left < right, (n, left, float(gap))
                    mid = (left + right)//2
                    children.extend(((left, mid), (mid+1, right)))
            blocks = children
    assert cases == sum(1 for a in range(CAP+1) for b in range(max(a, MESH-a), CAP+1)
                        if (a+b) % STRIDE == 0)
    assert stretch == CAP+1
    print(f"{cases:,} reflected arm pairs, {witnesses:,} witnesses, {stretch:,} stretch cases")
    print(f"uniform energy gain >= {BETA}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
