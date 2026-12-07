"""Replay the packed outer-cover witnesses with unbounded Python integers."""

import argparse
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
MODULE = HERE.parents[3] / "ErdosSwarm/Erdos530Gap96/InitialNumbers.lean"
NODES, CENTRES, UNIT = 130, 65, 2**20


def digits(word, bits):
    value = int(word, 16)
    if word != hex(value) or value < 0 or value.bit_length() > bits * NODES:
        raise ValueError(f"invalid {bits}-bit packed vector of length {NODES}")
    return [(value >> (bits * k)) % (1 << bits) for k in range(NODES)]


def weight(forward, d):
    narrow = 4194304 * max(1 - d, 0)
    if forward:
        return 1024 * max(128 - d, 0) + 4096 * max(16 - d, 0) + narrow
    return 832 * max(72 - d, 0) + narrow


def replay(data):
    if set(data) != {"forward", "backward", "rows"} or len(data["rows"]) != CENTRES:
        raise ValueError("expected two score tables and 65 rows")
    plus, minus = (digits(data[key], 13) for key in ("forward", "backward"))
    if plus[0] != minus[0]:
        raise ValueError("the two directions must share the endpoint ordinate")
    for side, table in ((True, plus), (False, minus)):
        for d, score in enumerate(table):
            w = weight(side, d)
            if score and (score + 1)**2 > 4 * w:
                raise ValueError(f"invalid score minorant at side {side}, distance {d}")
            # Independent check against the integer j attaining the envelope.
            j = max(1, isqrt(w))
            if j * (j + 1) < w:
                j += 1
            if not j * (j - 1) <= w <= j * (j + 1) or j * score > j * (j - 1) + w:
                raise ValueError(f"score exceeds envelope at side {side}, distance {d}")

    kernel = [weight(True, d) + weight(False, d) for d in range(NODES)]
    # Infinite-line sum of each integer hat is h². Divide by 128 to get
    # the continuous area in host coordinates, as in InitialWeights.energy_budget.
    area = Q(kernel[0] + 2 * sum(kernel[1:]), 128)
    tau, b = Q(2, 25), 192
    peak = 2047 + Q(max(weight(True, 0), weight(False, 0)), 2048)
    host_min = 10**14 / tau**2
    budget = area + 2 * b**2 + 2 * b * tau * 4200 / 10000 + kernel[0] / host_min
    if area != 238496 or peak > 4200 or budget >= Q(312236903, 1000):
        raise ValueError("the selected threshold fails to cover the collision budget")

    worst = None
    for i, (level, word) in enumerate(data["rows"]):
        if type(level) is not int or level <= 0:
            raise ValueError(f"invalid level at centre {i}")
        a = digits(word, 16)
        # Direct Toeplitz dot products, independent of the generator's prefix sums.
        pot = [sum(x * kernel[abs(j - k)] for k, x in enumerate(a)) for j in range(NODES)]
        for j in range(NODES):
            score = (plus if j > i else minus)[abs(j - i)]
            if UNIT * level > pot[j] + b * UNIT * score:
                raise ValueError(f"level exceeds potential plus score at centre {i}, node {j}")
        energy = Q(sum(x * p for x, p in zip(a, pot)), UNIT**2)
        bound = Q(46, 25) * level - energy
        if bound <= 313000:
            raise ValueError(f"quadratic bound {bound} fails at centre {i}")
        if worst is None or bound < worst[0]:
            worst = bound, i
    return worst, budget


def lean_source(data, source):
    start = "-- BEGIN generated tables\n"
    end = "-- END generated tables\n"
    before, generated = source.split(start)
    _, after = generated.split(end)
    rows = ",\n".join(f"  ({level}, {word})" for level, word in data["rows"])
    tables = (f"def scoreN (forward : Bool) (d : ℕ) : ℕ :=\n"
              f"  ((if forward then {data['forward']} else {data['backward']}) >>> (13 * d)) % 8192\n\n"
              f"def rows : Array (ℕ × ℕ) := #[\n{rows}]\n")
    return before + start + tables + end + after


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, default=HERE / "row.json")
    parser.add_argument("--emit-lean", type=Path, help="write the module with regenerated tables")
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    (bound, centre), budget = replay(data)
    print(f"{CENTRES} centres x {NODES} nodes; {args.certificate.stat().st_size} certificate bytes")
    print(f"minimum dual bound = {bound} at centre {centre}")
    print(f"strict threshold = 313000; minimum excess = {bound - 313000}")
    print(f"area + collision + triple allowance + diagonal <= {budget}")
    installed = MODULE.read_text()
    regenerated = lean_source(data, installed)
    if args.emit_lean:
        args.emit_lean.write_text(regenerated)
    elif regenerated != installed:
        raise ValueError("the checked-in Lean tables differ from the certificate")
