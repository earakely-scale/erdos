"""Compute exact Sidon maxima in order-two coset unions using the dense solver."""

import argparse
from random import Random
import subprocess

from check_lifts import is_sidon


def max_sidon(solver, modulus, points):
    instance = " ".join(str(x) for x in [modulus, len(points), *points])
    result = subprocess.run(
        [solver], input=instance + "\n", text=True,
        capture_output=True, check=True, timeout=15,
    )
    output = list(map(int, result.stdout.split()))
    reported_modulus, reported_size, maximum, nodes, *witness = output
    assert (reported_modulus, reported_size) == (modulus, len(points))
    assert len(witness) == len(set(witness)) == maximum
    assert set(witness) <= set(points) and is_sidon(witness, modulus)
    return maximum, nodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", help="path to the compiled maxsidon executable")
    args = parser.parse_args()
    rng = Random(530)
    print("q,trial,quotient_size,quotient_max,fibre_union_max,union_nodes")
    for quotient in (18, 27, 36, 45, 54):
        size = (4 * quotient + 8) // 9
        for trial in range(4):
            support = sorted(rng.sample(range(quotient), size))
            doubled = support + [a + quotient for a in support]
            quotient_max, _ = max_sidon(args.solver, quotient, support)
            ambient_max, nodes = max_sidon(args.solver, 2 * quotient, doubled)
            assert quotient_max <= ambient_max
            print(quotient, trial, size, quotient_max, ambient_max, nodes, sep=",")


if __name__ == "__main__":
    main()
