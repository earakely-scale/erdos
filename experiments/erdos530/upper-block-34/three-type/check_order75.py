"""Replay the order-75 counts, their group arithmetic, and the sharp witnesses."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd
from operator import add, mul, sub
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


class ProductGroup:
    """Cartesian tuples, in the order in which the C programs number points."""

    def __init__(self, factors):
        self.factors = factors
        self.points = [p[::-1] for p in product(*(range(n) for n in factors[::-1]))]
        self.index = {p: i for i, p in enumerate(self.points)}
        self.plus = self.table(add)
        self.minus = self.table(sub)

    def table(self, op):
        def entry(x, y):
            value = tuple(op(a, b) % n for a, b, n in zip(x, y, self.factors))
            return self.index[value]
        return [[entry(x, y) for y in self.points] for x in self.points]

    @cache
    def sums(self, S, T):
        return frozenset(self.plus[s][t] for s in S for t in T)

    @cache
    def differences(self, S, T):
        return frozenset(self.minus[s][t] for s in S for t in T)

    @cache
    def internal(self, S):
        gaps = self.differences(S, S) - {0}
        off = frozenset(self.plus[s][t] for s, t in combinations(S, 2))
        sums = self.sums(S, S)
        k = len(S)
        sidon = len(gaps) == k * (k - 1) and len(sums) == k * (k + 1) // 2
        return sidon, gaps, off, sums

    def admissible_coverage(self, A, X, Y):
        """Return the shift-2 coverage of an admissible triple, and zero otherwise."""
        a_ok, d_a, off_a, sums_a = self.internal(A)
        x_ok, d_x, _, sums_x = self.internal(X)
        y_ok, d_y, _, _ = self.internal(Y)
        if not (a_ok and x_ok and y_ok):
            return 0
        if not (d_a.isdisjoint(d_x) and d_a.isdisjoint(d_y) and d_x.isdisjoint(d_y)):
            return 0
        if not d_a.isdisjoint(self.differences(X, Y)):
            return 0
        if not off_a.isdisjoint(sums_x):
            return 0
        if not sums_a.isdisjoint(self.sums(X, Y)):
            return 0
        return len(self.differences(X, A) | self.differences(A, X) | self.differences(Y, A))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def compile_c(source, binary):
    subprocess.run(["cc", "-O3", "-std=gnu11", "-Wall", "-Wextra", "-Werror",
                    "-I", str(HERE), str(source), "-o", str(binary)], check=True)


# Both enumerators use these tables. Export every entry to the independent tuple checker.
TABLE_DUMP = r"""
#include "product_group.h"
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    int n = atoi(argv[1]);
    if (n < 2 || n > 128 || !init_group(n, argc - 2, argv + 2)) return 2;
    for (int a = 0; a < n; a++)
        for (int b = 0; b < n; b++)
            printf("%d %d\n", group_add(a, b), group_sub(a, b));
    for (int u = 0; u < group_unit_count; u++)
        for (int a = 0; a < n; a++)
            printf("%d\n", group_affine(u, a, 0));
    return 0;
}
"""


def check_tables(binary, group):
    n = len(group.points)
    command = [binary, str(n), *map(str, group.factors)]
    output = subprocess.check_output(command, text=True).splitlines()
    expected = [f"{a} {b}" for row_a, row_b in zip(group.plus, group.minus)
                for a, b in zip(row_a, row_b)]
    multiplication = group.table(mul)
    units = [i for i, x in enumerate(group.points)
             if all(gcd(a, m) == 1 for a, m in zip(x, group.factors))]
    expected.extend(str(value) for u in units for value in multiplication[u])
    check(output[1:] == expected, f"group table mismatch for {group.factors}")
    print(f"Tuple arithmetic {group.factors} passed for {n*n} sums, {n*n} differences"
          f" and {len(units)} unit permutations.")


def search(binary, n, k, factors=()):
    output = subprocess.check_output([binary, str(n), str(k), *map(str, factors)], text=True)
    census = re.search(r"Sidon k-sets(?: \(by sums\))? (\d+), affine orbits of [AX] (\d+)", output)
    total = re.search(r"^labelled admissible triples: (\d+)$", output, re.M)
    hist = re.search(r"^coverage distribution:(.*)$", output, re.M)
    check(census and total and hist, "missing search output")
    coverage = {int(a): int(b) for a, b in re.findall(r"(\d+):(\d+)", hist[1])}
    check(sum(coverage.values()) == int(total[1]), "inconsistent coverage and triple counts")
    check(("no admissible triple" in output.splitlines()) == (int(total[1]) == 0),
          "witness flag and labelled count disagree")
    if "rejected by full()" in output:
        check("rejected by full(): 0\n" in output, "a complete triple failed the direct predicate")
    return (int(census[1]), int(census[2]), int(total[1]), coverage), output


def controls(binaries):
    # The first three rows are the accepted cyclic classifications in NEAR_TILING.md.
    for n, k, sidon, orbits, hist in (
        (12, 2, 60, 4, {9: 3072, 10: 1344, 11: 864}),
        (27, 3, 2592, 6, {21: 22842, 22: 35964, 23: 45198, 24: 26244}),
        (48, 4, 119040, 184, {37: 1536, 38: 1536, 39: 3072, 41: 3072}),
    ):
        expected = (sidon, orbits, sum(hist.values()), hist)
        for binary in binaries:
            check(search(binary, n, k)[0] == expected, f"cyclic control failed at {n}")
        print(f"C{n}, k={k}: both searches reproduce {sum(hist.values())} triples"
              f" and the coverage histogram {hist}.")

    group = ProductGroup((4, 4))
    pairs = list(combinations(range(16), 2))
    hist = Counter(group.admissible_coverage(A, X, Y) for A, X, Y in product(pairs, repeat=3))
    del hist[0]
    for binary in binaries:
        census, _ = search(binary, 16, 2, (4, 4))
        check(census[2:] == (sum(hist.values()), hist), "noncyclic direct count mismatch")
    print(f"C4 x C4, k=2: all {len(pairs)**3} triples checked directly, "
          f"{sum(hist.values())} admissible, coverage {dict(sorted(hist.items()))}.")


def check_witnesses(plane):
    cyclic = ProductGroup((75,))
    cyclic_witness = ((0, 1, 3, 7), (0, 9, 14, 22), (9, 27, 37, 48))
    plane_witness = (
        ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 2, 0)),
        ((0, 0, 0), (0, 0, 1), (2, 2, 1), (1, 0, 2)),
        ((0, 0, 1), (0, 2, 2), (1, 3, 3), (0, 4, 4)),
    )
    encoded = tuple(tuple(plane.index[p] for p in S) for S in plane_witness)
    for group, sets in ((cyclic, cyclic_witness), (plane, encoded)):
        check(all(len(set(S)) == 4 for S in sets), "witness cardinality mismatch")
        coverage = group.admissible_coverage(*sets)
        check(coverage > 0, "four-point witness failed the four conditions")
        print(f"Direct witness {group.factors}, k=4: all four conditions hold, coverage {coverage}.")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        binaries = [work / "A-first", work / "X-first"]
        for name, binary in zip(("admissible_kkk", "admissible_kkk_x"), binaries):
            compile_c(HERE / (name + ".c"), binary)
        dumper = work / "tables.c"
        dumper.write_text(TABLE_DUMP)
        compile_c(dumper, work / "tables")
        plane = ProductGroup((3, 5, 5))
        invariant = ProductGroup((5, 15))
        for group in (plane, invariant):
            check_tables(work / "tables", group)
        iso = [plane.index[(v % 3, u, v % 5)] for u, v in invariant.points]
        check(len(set(iso)) == 75 and all(iso[invariant.plus[a][b]] == plane.plus[iso[a]][iso[b]]
              for a, b in product(range(75), repeat=2)), "CRT isomorphism failed")
        print("C5 x C15 to C3 x C5 x C5: bijection and all 5625 additions checked.")
        controls(binaries)
        check_witnesses(plane)

        for group_name, encodings, expected in (
            ("C75", ((), ()), (8619750, 2916, 0, {})),
            ("C3 x C5 x C5", (plane.factors, invariant.factors), (8542800, 3667, 0, {})),
        ):
            for binary, factors in zip(binaries, encodings):
                result, output = search(binary, 75, 5, factors)
                check(result == expected, f"order-75 census mismatch: {result}")
                print(f"\n{group_name}, {binary.name}")
                print(output.rstrip())


if __name__ == "__main__":
    main()
