"""Exact comparisons and a finite distance-packing example for the #530 cap."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def cap_sign(z):
    """Sign of z^2 + 2z - 2 - (3 + 2 sqrt(2))(1-z)^2 at a rational z."""
    a = z * z + 2 * z - 2 - 3 * (1 - z) ** 2
    b = 2 * (1 - z) ** 2
    if a < 0:
        return -1
    difference = a * a - 2 * b * b
    return (difference > 0) - (difference < 0)


def check_caps():
    xi = F(1, 1024)

    def old_count(z):
        return z * z + 2 * z - F(5, 2) * (1 + xi - z) - 2 - xi**2

    old_lower, old_upper = F("0.84272410"), F("0.84272411")
    assert old_count(old_lower) < 0 < old_count(old_upper)
    assert F(1, 3) < F(5, 2) * (1 + xi - old_upper)
    assert F(5, 2) * (1 + xi - old_lower) < F(1, 2)
    assert cap_sign(F("0.79884403")) < 0 < cap_sign(F("0.79884404"))
    assert cap_sign(F("0.89378075") ** 2) < 0 < cap_sign(F("0.89378076") ** 2)
    print("Old counting root in (0.84272410, 0.84272411)")
    print("New counting root in (0.79884403, 0.79884404)")
    print("A3 floor in (0.89378075, 0.89378076)")

    x = F(81, 100)
    h = F(1, 3)
    assert (1 + (1 - x) / h) ** 2 > 2  # x + (sqrt(2)-1)h < 1
    square_sum = 3 * h * h
    assert x * x + 2 * x < 2 + square_sum
    upper = F(5828428, 10**6)
    assert upper > 3 and (upper - 3) ** 2 > 8
    assert upper * (1 - x) ** 2 < square_sum
    print(f"At x=0.81 three inverse-fixed groups have sum of squares {square_sum}")
    print(f"The joint bound is strictly below {upper * (1 - x) ** 2}")


def check_deletion():
    q = F(103, 150)
    delta = 1 - q
    kappa = F(7687, 10000)
    split = F(18167, 20000)
    slope = F(2880000, 391819)
    upper = F(5828428, 10**6)
    assert 0 < kappa < split < 1 and 1 - 1 / slope < split and delta * slope > 1
    assert upper > 3 and (upper - 3) ** 2 > 8

    def count_bound(x):
        return (2 + upper * (1 - x) ** 2 - x * x) / (2 * x)

    for name, x, t in (
        ("count at target", kappa, count_bound(kappa)),
        ("count at split", split, count_bound(split)),
        ("slope at split", split, slope * (1 - split)),
    ):
        margin = kappa - q * (x + delta * t)
        assert margin > F(1, 50000)
        print(f"{name}: margin {margin} > 1/50000")
    coefficient_sq = kappa * kappa / q
    assert coefficient_sq < F("0.92765") ** 2
    print(f"Squared Sidon coefficient bound {coefficient_sq} < (0.92765)^2")


def check_partners():
    """Compare actual doubles with the inverse-group count after discarding incidences."""
    seed = (100001, 100004, 100016, 100064, 100256)
    # Each entry specifies the map from a site to its label and the chosen labels.
    groups = {
        (1, 10000): seed[:3],
        (1, -10000): seed[2:4],
        (-1, 260000): (seed[0], seed[1], seed[3], seed[4]),
    }
    assigned = {}
    discarded = set()
    for (sign, shift), labels in groups.items():
        for a in labels:
            u = sign * (a - shift)
            assert u not in assigned and u not in seed
            assigned[u] = (sign, shift)
            if sign == 1:
                discarded.add((u, a))  # All these translation distances equal 10000.
    discarded.add((seed[0] - 10000, seed[3]))
    seed_distances = {b - a for a, b in combinations(seed, 2)}
    rows = defaultdict(list)
    for u, a in product(assigned, seed):
        if (u, a) not in discarded:
            rows[abs(u - a)].append((u, a))
    assert seed_distances.isdisjoint(rows)
    assert max(map(len, rows.values())) == 2
    doubled = {pair for row in rows.values() if len(row) == 2 for pair in row}

    inverse_product = sum(
        len(labels) * len(groups.get((sign, -sign * shift), ()))
        for (sign, shift), labels in groups.items()
    )
    candidates = set()
    for u, v in product(assigned, repeat=2):
        sign, shift = assigned[u]
        if assigned[v] != (sign, -sign * shift):
            continue
        first = (u, sign * (v - shift))
        other = (v, sign * u + shift)
        assert abs(first[0] - first[1]) == abs(other[0] - other[1])
        if first != other and first not in discarded and other not in discarded:
            candidates.add(first)
    assert candidates == doubled
    assert inverse_product - len(assigned) - 2 * len(discarded) <= len(doubled) <= inverse_product
    print(f"Inverse-group example: {inverse_product} ordered candidates, {len(doubled)} surviving incidences in doubles")


def check_layers():
    """Enumerate the exceptions and the surviving distance matchings in Lemma 2."""
    seed = (1, 2, 4, 8, 16, 32)
    # Each layer embeds its chosen seed labels at sign * label + shift.
    layers = (
        (1, 0, seed),
        (1, 60, (1, 2, 4, 16, 32)),
        (-1, 91, (1, 2, 4, 8, 16)),
        (1, 135, (1, 8, 16, 32)),
        (-1, 190, (1, 2, 8, 32)),
    )
    label = {}
    layer_of = {}
    for i, (sign, shift, labels) in enumerate(layers):
        for a in labels:
            u = sign * a + shift
            assert u not in label
            label[u] = a
            layer_of[u] = i
    sites = sorted(label)
    fibres = Counter(label.values())
    pairs = list(combinations(sites, 2))
    same_label = {p for p in pairs if label[p[0]] == label[p[1]]}
    edges = same_label | {(2, 61), (4, 75), (8, 92), (32, 143)}
    assert edges.issubset(pairs)
    assert all((a, b) not in edges for a, b in combinations(seed, 2))
    sums = Counter(a + b for a, b in product(seed, repeat=2))
    differences = Counter(a - b for a, b in product(seed, repeat=2) if a != b)
    multiplicity = max(max(sums.values()), max(differences.values()))

    removed = same_label | edges
    progressions = 0
    for a, b, c in combinations(sites, 3):
        if a + c == 2 * b:
            removed.update(((a, b), (b, c)))
            progressions += 1
    edge_free_quads = 0
    for a, b, c, d in combinations(sites, 4):
        if a + d == b + c:
            quad_pairs = list(combinations((a, b, c, d), 2))
            if edges.isdisjoint(quad_pairs):
                removed.update(quad_pairs)
                edge_free_quads += 1

    def label_map(i, k):
        """Integer isometry between the two layer coordinates of the same label."""
        sign_i, shift_i, _ = layers[i]
        sign_k, shift_k, _ = layers[k]
        sign = sign_i * sign_k
        return sign, shift_k - sign * shift_i

    def intersections(i, k, sign, shift):
        return sum(layer_of.get(sign * u + shift) == k for u in sites if layer_of[u] == i)

    by_distance = defaultdict(list)
    for p in pairs:
        if p not in removed:
            by_distance[p[1] - p[0]].append(p)
    exceptions = set()
    cases = Counter()
    for representations in by_distance.values():
        for p, other in combinations(representations, 2):
            assert set(p).isdisjoint(other)
            crossed = False
            for (u, v), (w, z) in product((p, p[::-1]), (other, other[::-1])):
                if tuple(sorted((u, w))) not in edges:
                    continue
                crossed = True
                sign = (z - w) // (v - u)
                shift = w - sign * u
                assert abs(sign) == 1 and sign * v + shift == z
                first_layers = layer_of[u], layer_of[w]
                second_layers = layer_of[v], layer_of[z]
                if (sign, shift) != label_map(*second_layers):
                    assert intersections(*second_layers, sign, shift) <= multiplicity
                    cases["second map differs"] += 1
                    exceptions.update((p, other))
                elif (sign, shift) != label_map(*first_layers):
                    assert intersections(*first_layers, sign, shift) <= multiplicity
                    cases["first map differs"] += 1
                    exceptions.update((p, other))
                else:
                    assert label[u] == label[w] and label[v] == label[z]
                    cases["both maps agree"] += 1
            assert crossed

    remaining = Counter()
    for representations in by_distance.values():
        good = [p for p in representations if p not in exceptions]
        if good:
            a, b = sorted(label[u] for u in good[0])
            assert a != b
            assert all(sorted((label[u], label[v])) == [a, b] for u, v in good)
            assert len({u for p in good for u in p}) == 2 * len(good)
            assert len(good) ** 2 <= fibres[a] * fibres[b]
            remaining[len(good)] += 1
    assert set(cases) == {"second map differs", "first map differs", "both maps agree"}
    assert max(remaining) >= 3
    print(f"Copy example: {len(sites)} sites, {len(layers)} layers, seed multiplicity {multiplicity}")
    print(f"Progressions {progressions}, edge-free additive four-sets {edge_free_quads}")
    for name in sorted(cases):
        print(f"  {name}: {cases[name]} crossed-edge comparisons")
    print("Surviving distances by matching size:", sorted(remaining.items()))


if __name__ == "__main__":
    check_caps()
    check_deletion()
    check_partners()
    check_layers()
