"""Generate polynomial refutations for the planar three-distance bound."""

import argparse
import json
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path

from integer_polys import Deduction, ONE, X, Y, quotient_if_divides


CERTIFICATE = Path(__file__).with_name("certificate.json")


def coordinates(profile, lengths):
    r, s, t = (lengths[i] for i in profile)
    return 2 + 2 * r - s - t, t - s


def constraint(base, u, v, distance):
    return base * u * u + (4 - base) * v * v - 4 * base * (4 - base) * distance


def node(base, lengths, profile):
    u, v = coordinates(profile, lengths)
    return constraint(base, u, v, lengths[profile[0]])


def pair(base, lengths, p, q, label):
    u, v = coordinates(p, lengths)
    w, z = coordinates(q, lengths)
    return constraint(base, u - w, v - z, lengths[label])


def control(vertices, label, base_id, lengths, vanishes, four):
    o, u, v, *extra = vertices
    if (label(o, u), label(o, v), label(u, v)) != (0, 0, base_id):
        raise ValueError("incorrect control anchor")
    profiles = {p: (label(o, p), label(u, p), label(v, p)) for p in extra}
    base = lengths[base_id]
    for profile in profiles.values():
        if not vanishes(node(base, lengths, profile)):
            raise ValueError(f"control profile fails its point equation: {profile}")
    for p, q in combinations(extra, 2):
        if not vanishes(pair(base, lengths, profiles[p], profiles[q], label(p, q))):
            raise ValueError(f"control edge fails its distance equation: {p}, {q}")
    indices = tuple(sorted(9 * a + 3 * b + c for a, b, c in profiles.values()))
    if len(set(indices)) != 4 or indices not in four:
        raise ValueError(f"missing seven-point control: {indices}")
    return indices


def controls(base_id, four):
    ring = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    u, v = ring[0], ring[1 + base_id]
    wheel = [(0, 0), u, v] + [p for p in ring if p not in (u, v)]

    def wheel_label(p, q):
        weight = (p[0] - q[0]) ** 2 + 3 * (p[1] - q[1]) ** 2
        return (4, 12, 16).index(weight)

    indices = control(wheel, wheel_label, base_id, (1, 3, 4), lambda f: f == 0, four)
    print("  wheel:", *indices)
    if base_id == 1:
        t = X
        cubic = t * t * t + t * t - 2 * t - 1

        def chord_label(i, j):
            return min((i - j) % 7, (j - i) % 7) - 1

        indices = control((0, 1, 6, 2, 3, 4, 5), chord_label, base_id,
                          (ONE, 2 + t, (1 + t) * (1 + t)),
                          lambda f: quotient_if_divides(f, cubic) is not None, four)
        print("  regular heptagon:", *indices)


def search(k, base_id):
    lengths = (ONE, X, Y)[:k]
    base = lengths[base_id]
    nonzero = []
    if k >= 2:
        nonzero.extend((X, X - 1))
    if k == 3:
        nonzero.extend((Y, Y - 1, X - Y))
    if base_id == 1:
        nonzero.append(X - 4)
    profiles = tuple(product(range(k), repeat=3))
    nodes = [node(base, lengths, p).primitive() for p in profiles]

    @cache
    def edge(i, j):
        return prod((pair(base, lengths, profiles[i], profiles[j], label)
                     for label in range(k)), start=ONE).primitive()

    previous = {()}
    rejected = []
    levels = []
    for size in range(1, 6):
        kept = set()
        tested = 0
        for candidate in combinations(range(len(profiles)), size):
            if not all(subset in previous for subset in combinations(candidate, size - 1)):
                continue
            tested += 1
            equations = [nodes[i] for i in candidate]
            equations.extend(edge(i, j) for i, j in combinations(candidate, 2))
            proof = Deduction(equations, nonzero).derive()
            if proof is None:
                kept.add(candidate)
            else:
                rejected.append({"profiles": candidate, **proof})
        levels.append([tested, len(kept)])
        if size == 4:
            four = kept
        previous = kept
    if previous:
        raise ValueError(f"unexcluded five-profile sets: {sorted(previous)}")
    print(f"labels={k}, base={('1', 'x')[base_id]}")
    print("  tested: ", *(n for n, _ in levels))
    print("  survive:", *(n for _, n in levels))
    if k == 3:
        controls(base_id, four)
    return {"labels": k, "base": base_id, "levels": levels, "refutations": rejected}


def certificate_bytes(cases):
    # One refutation per line keeps the arithmetic data diffable.
    compact = (",", ":")
    lines = ['{"version":1,"cases":[']
    for i, case in enumerate(cases):
        header = {key: value for key, value in case.items() if key != "refutations"}
        lines.append(json.dumps(header, separators=compact)[:-1] + ',"refutations":[')
        lines.append(",\n".join(json.dumps(p, separators=compact) for p in case["refutations"]))
        lines.append("]}" + ("," if i + 1 < len(cases) else ""))
    lines.append("]}")
    return ("\n".join(lines) + "\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="replace certificate.json with the regenerated certificate")
    args = parser.parse_args()
    cases = [search(k, b) for k in range(1, 4) for b in range(min(k, 2))]
    output = certificate_bytes(cases)
    if args.write:
        CERTIFICATE.write_bytes(output)
    elif output != CERTIFICATE.read_bytes():
        raise ValueError("regeneration differs from certificate.json")
    proofs = [p for case in cases for p in case["refutations"]]
    print(f"{len(proofs)} refutations, {sum(len(p['steps']) for p in proofs)} arithmetic steps,"
          f" {len(output)} bytes.")


if __name__ == "__main__":
    main()
