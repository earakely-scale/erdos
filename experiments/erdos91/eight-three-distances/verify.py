"""Independently check certificate.json using SymPy polynomials over ZZ."""

import argparse
import json
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path

from sympy import Poly, ZZ, symbols


X, Y, T = symbols("X Y T")


def require(test, message):
    if not test:
        raise ValueError(message)


def poly(expression):
    return Poly(expression, X, Y, domain=ZZ)


ONE = poly(1)


def primitive(p):
    _, normalized = p.primitive()
    return -normalized if normalized.LC() < 0 else normalized


@cache
def monomial(i, j):
    require(type(i) is int and type(j) is int and i >= 0 and j >= 0, "invalid monomial")
    return Poly.from_dict({(i, j): 1}, (X, Y), domain=ZZ)


def lookup(values, i):
    require(type(i) is int and 0 <= i < len(values), "invalid instruction reference")
    return values[i]


class Gram:
    def __init__(self, k, base_id):
        self.k = k
        self.lengths = (ONE, poly(X), poly(Y))[:k]
        self.base = self.lengths[base_id]
        self.profiles = list(product(range(k), repeat=3))
        self.factors = []
        if k >= 2:
            self.factors += [poly(X), poly(X - 1)]
        if k == 3:
            self.factors += [poly(Y), poly(Y - 1), poly(X - Y)]
        if base_id == 1:
            self.factors += [poly(X - 4)]

    def dots(self, i):
        r, s, t = (self.lengths[j] for j in self.profiles[i])
        return 1 + r - s, 1 + r - t

    def det(self, a, b, z):
        # Determinant of [[2,c,a], [c,2,b], [a,b,2z]], where c=2-base.
        c = 2 - self.base
        return 2 * (4 - c * c) * z - 2 * a * a - 2 * b * b + 2 * c * a * b

    @cache
    def node(self, i):
        a, b = self.dots(i)
        return self.det(a, b, self.lengths[self.profiles[i][0]])

    @cache
    def pair(self, i, j, label):
        a, b = self.dots(i)
        c, d = self.dots(j)
        return self.det(a - c, b - d, self.lengths[label])

    @cache
    def edge(self, i, j):
        return prod((self.pair(i, j, label) for label in range(self.k)), start=ONE)

    def inputs(self, ids):
        equations = [self.node(i) for i in ids]
        equations.extend(self.edge(i, j) for i, j in combinations(ids, 2))
        return [primitive(p) for p in equations]


def check_proof(gram, ids, proof):
    values = gram.inputs(ids)
    for step in proof["steps"]:
        if len(step) == 9 and step[0] == "add":
            _, i, a, u, v, j, b, w, z = step
            require(type(a) is int and type(b) is int, "invalid integer coefficient")
            value = a * monomial(u, v) * lookup(values, i) + b * monomial(w, z) * lookup(values, j)
        elif len(step) == 3 and step[0] == "div":
            _, i, k = step
            value = lookup(values, i).exquo(lookup(gram.factors, k))
        else:
            raise ValueError(f"invalid arithmetic instruction {step}")
        values.append(primitive(value))
    require(lookup(values, proof["one"]) == ONE, f"no constant contradiction for {ids}")


def control(gram, order, label, parameters, relation, four):
    o, u, v, *extra = order
    require(label(o, u) == label(o, v) == 0, "unit legs required")
    require(gram.lengths[label(u, v)] == gram.base, "incorrect anchor base")
    ids = [gram.profiles.index((label(o, q), label(u, q), label(v, q))) for q in extra]
    require(len(set(ids)) == 4 and tuple(sorted(ids)) in four, "seven-point control pruned")
    equations = [gram.node(i) for i in ids]
    for s, t in combinations(range(4), 2):
        equations.append(gram.pair(ids[s], ids[t], label(extra[s], extra[t])))
    for p in equations:
        value = p.as_expr().subs(parameters)
        if relation is None:
            require(value == 0, "wheel determinant did not vanish")
        else:
            require(Poly(value, T, domain=ZZ).rem(relation).is_zero,
                    "heptagon determinant did not vanish")
    return tuple(sorted(ids))


def anchored_profiles(gram, base_id, label, noncollinear):
    """Collect profiles of an actual seven-point model over all anchor and label choices."""
    cases = set()
    for o, u, v in permutations(range(7), 3):
        leg = label(o, u)
        if leg != label(o, v) or not noncollinear(o, u, v):
            continue
        for remaining in permutations(i for i in range(3) if i != leg):
            labels = (leg, *remaining)
            if labels.index(label(u, v)) != base_id:
                continue
            ids = []
            for q in range(7):
                if q not in (o, u, v):
                    profile = tuple(labels.index(label(p, q)) for p in (o, u, v))
                    ids.append(gram.profiles.index(profile))
            cases.add(tuple(sorted(ids)))
    return cases


def controls(gram, base_id, four):
    # The center has label 6. On the six-cycle the three chord lengths are
    # 1, sqrt(3) and 2, while every radius has length 1.
    def wheel_label(i, j):
        if 6 in (i, j):
            return 0
        return min(abs(i - j), 6 - abs(i - j)) - 1

    def heptagon_label(i, j):
        return min(abs(i - j), 7 - abs(i - j)) - 1

    v = base_id + 1
    order = [6, 0, v] + [i for i in range(1, 6) if i != v]
    print("  wheel:", *control(gram, order, wheel_label, {X: 3, Y: 4}, None, four))
    if base_id == 1:
        relation = Poly(T ** 3 + T ** 2 - 2 * T - 1, T, domain=ZZ)
        ids = control(gram, [0, 1, 6, 2, 3, 4, 5], heptagon_label,
                      {X: 2 + T, Y: (1 + T)**2}, relation, four)
        print("  regular heptagon:", *ids)

    def wheel_noncollinear(o, u, v):
        squared = (1, 3, 4)
        return squared[wheel_label(u, v)] < 4 * squared[wheel_label(o, u)]

    wheel = anchored_profiles(gram, base_id, wheel_label, wheel_noncollinear)
    heptagon = anchored_profiles(gram, base_id, heptagon_label, lambda o, u, v: True)
    require(wheel | heptagon == four, "four-profile set without a geometric realization")
    print(f"  realized four-profile sets: {len(wheel)} wheel, {len(heptagon)} heptagon")


def verify_case(case, k, base_id):
    require((case["labels"], case["base"]) == (k, base_id), "incorrect parameter case")
    gram = Gram(k, base_id)
    bad = set()
    for proof in case["refutations"]:
        ids = tuple(proof["profiles"])
        require(1 <= len(ids) <= 5 and all(type(i) is int and 0 <= i < k**3 for i in ids),
                "invalid profile indices")
        require(tuple(sorted(set(ids))) == ids and ids not in bad, "unsorted or duplicate refutation")
        check_proof(gram, ids, proof)
        bad.add(ids)

    levels = []
    used = set()
    for size in range(1, 6):
        kept = set()
        tested = 0
        for ids in combinations(range(k**3), size):
            if any(part in bad for n in range(1, size) for part in combinations(ids, n)):
                continue
            tested += 1
            if ids in bad:
                used.add(ids)
            else:
                kept.add(ids)
        levels.append([tested, len(kept)])
        if k == 3 and base_id == 1 and size == 2:
            # Pairs (x,1,x), (x,x,1) extend the unit-side regular pentagon.
            # The third squared length Y is free throughout this component.
            require((10, 12) in kept, "positive-dimensional control pruned")
            for p in (gram.node(10), gram.node(12), gram.pair(10, 12, 0)):
                p.exquo(poly(X**2 - 3 * X + 1))
        if size == 4:
            four = kept
    require(not kept, f"five-profile sets without refutations: {sorted(kept)}")
    require(used == bad and levels == case["levels"], "incorrect refutation census")
    print(f"labels={k}, base={('1', 'x')[base_id]}")
    print("  tested: ", *(n for n, _ in levels))
    print("  survive:", *(n for _, n in levels))
    print(f"  all {comb(k**3, 5)} five-profile sets covered")
    if k == 3:
        controls(gram, base_id, four)
        if base_id == 1:
            print("  pentagon: profiles 10, 12; Y free")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).with_name("certificate.json"))
    args = parser.parse_args()
    data = json.loads(args.certificate.read_bytes())
    cases = [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)]
    require(data["version"] == 1 and len(data["cases"]) == len(cases), "incorrect certificate header")
    for case, (k, base_id) in zip(data["cases"], cases):
        verify_case(case, k, base_id)
    proofs = [p for case in data["cases"] for p in case["refutations"]]
    print(f"Checked {len(proofs)} refutations and {sum(len(p['steps']) for p in proofs)} arithmetic steps.")


if __name__ == "__main__":
    main()
