"""Independent stdlib sampler and full-table membership check for five-vertex eight-edge catalogs."""
import argparse
from functools import cache
import gzip
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import random

if not __debug__:
    raise SystemExit("run without -O so that the checks execute")

# Missing edges of K5, number of star orbits and order of the automorphism group.
GRAPHS = {
    "H5:m8#1": ({(2, 4), (3, 4)}, 2382, 4),
    "H5:m8#2": ({(1, 4), (2, 3)}, 996, 8),
}
EDGES = tuple(e for e in combinations(range(5), 2) if e not in GRAPHS["H5:m8#2"][0])
SIZE = 1 << len(EDGES)
MASKS = range(SIZE)


def is_matching(mask, graph_edges=EDGES):
    ends = [v for i, e in enumerate(graph_edges) if mask >> i & 1 for v in e]
    return len(ends) == len(set(ends))


def connected_edges(mask, graph_edges=EDGES):
    edges = [set(e) for i, e in enumerate(graph_edges) if mask >> i & 1]
    vertices = set(edges[0])
    for _ in edges:
        for edge in edges:
            if vertices & edge:
                vertices |= edge
    return all(edge <= vertices for edge in edges)


class ClassList:
    """lookup(table) checks all 256 winners and returns the canonical orbit ID and class key."""

    def __init__(self, path):
        with gzip.open(path, "rt") as catalog:
            header = json.loads(next(catalog))
            self.graph = header["graph"]
            missing, count, symmetries = GRAPHS[self.graph]
            self.edges = tuple(e for e in combinations(range(5), 2) if e not in missing)
            assert header == dict(graph=self.graph, edges=list(map(list, self.edges)), orbits=count, bound=2)
            self.rows = {}
            self.by_layers = {}
            for line in catalog:
                i, layers, pairs, keys = json.loads(line)
                assert i == len(self.rows) and keys == sorted(set(keys))
                assert keys and 0 <= keys[0] <= keys[-1] < 1 << len(pairs)
                self.rows[i] = tuple(layers), pairs, frozenset(keys)
                self.by_layers[tuple(layers)] = i
        assert len(self.rows) == len(self.by_layers) == count
        self.matchings = [m for m in MASKS if is_matching(m, self.edges)]
        self.options = [[m for m in self.matchings if m & x == m] for x in MASKS]
        self.pairs = [(i, j) for i, j in combinations(range(len(self.edges)), 2)
                      if set(self.edges[i]) & set(self.edges[j])]
        self.maps = []
        for perm in permutations(range(5)):
            edges = [tuple(sorted((perm[u], perm[v]))) for u, v in self.edges]
            if set(edges) == set(self.edges):
                image = [1 << self.edges.index(e) for e in edges]
                self.maps.append([sum(b for i, b in enumerate(image) if x >> i & 1) for x in MASKS])
        assert len(self.maps) == symmetries

        # All connected components that can occur in a symmetric difference.
        self.supports = sorted({m | n for m, n in combinations(self.matchings, 2)
                                if not m & n and connected_edges(m | n, self.edges)})
        self.supersets = [sum(1 << x for x in MASKS if x & c == c) for c in MASKS]
        # For each local winner, list the matchings it can strictly improve by replacement.
        self.improves = {(c, w): [i for i, m in enumerate(self.matchings)
                                   if m & c != w and ((m & ~c) | w) in self.matchings]
                         for c in self.supports for w in self.options[c]}

    def table(self, weights):
        scores = {m: sum(w for i, w in enumerate(weights) if m >> i & 1) for m in self.matchings}
        assert len(set(scores.values())) == len(scores)
        return tuple(max(options, key=scores.__getitem__) for options in self.options)

    def canonical(self, table):
        if len(table) != SIZE or any(m < 0 or m & ~x for x, m in enumerate(table)):
            raise ValueError("expected a winning submask for each of the 256 retained sets")
        higher = [0] * len(self.edges)
        for i, j in self.pairs:
            a, b = 1 << i, 1 << j
            winner = table[a | b]
            if winner == a:
                higher[j] |= a
            elif winner == b:
                higher[i] |= b
            else:
                raise ValueError("invalid incident-pair winner")
        layers = []
        left = SIZE - 1
        while left:
            top = sum(1 << i for i, h in enumerate(higher) if left >> i & 1 and not left & h)
            if not top:
                raise ValueError("cyclic incident-pair winners")
            layers.append(top)
            left ^= top
        images = [tuple(p[s] for s in layers) for p in self.maps]
        least = min(images)
        assert images.count(least) == 1  # this graph's star orders have trivial stabilizer
        p = self.maps[images.index(least)]
        result = [0] * SIZE
        for x, winner in enumerate(table):
            result[p[x]] = p[winner]
        return self.by_layers[least], tuple(result)

    def exclude(self, viable, support, winner):
        for i in self.improves[support, winner]:
            viable[i] &= ~self.supersets[support]

    @cache
    def fixed_comparisons(self, orbit):
        layers, pairs, _ = self.rows[orbit]
        weights = [next(rank * SIZE + (1 << i) for rank, layer in enumerate(reversed(layers), 1)
                        if layer >> i & 1) for i in range(len(self.edges))]
        base = self.table(weights)
        undecided = {a | b for a, b in pairs}
        assert len(undecided) == len(pairs) and undecided <= set(self.supports)
        viable = [self.supersets[m] for m in self.matchings]
        for c in self.supports:
            if c not in undecided:
                self.exclude(viable, c, base[c])
        return viable

    def reconstruct(self, orbit, key):
        """Remove each matching that admits a strict improvement on a retained component."""
        viable = self.fixed_comparisons(orbit).copy()
        for j, (a, b) in enumerate(self.rows[orbit][1]):
            self.exclude(viable, a | b, b if key >> j & 1 else a)
        assigned = 0
        table = [0] * SIZE
        for m, sets in zip(self.matchings, viable):
            assert not assigned & sets
            assigned |= sets
            while sets:
                bit = sets & -sets
                table[bit.bit_length() - 1] = m
                sets ^= bit
        assert assigned == (1 << SIZE) - 1
        return tuple(table)

    def lookup(self, table):
        orbit, canonical = self.canonical(table)
        _, pairs, keys = self.rows[orbit]
        key = 0
        for j, (a, b) in enumerate(pairs):
            w = canonical[a | b]
            if w not in (a, b):
                raise ValueError("invalid local winner")
            if w == b:
                key |= 1 << j
        if key not in keys or self.reconstruct(orbit, key) != canonical:
            raise ValueError("full table absent from catalog")
        return orbit, key

    def audit(self):
        """Check the orbit and local choices recovered from every decoded full table."""
        digest = sha256()
        count = 0
        for orbit, (_, pairs, keys) in sorted(self.rows.items()):
            for key in sorted(keys):
                table = self.reconstruct(orbit, key)
                assert self.canonical(table) == (orbit, table)
                assert all(table[a | b] == (b if key >> j & 1 else a)
                           for j, (a, b) in enumerate(pairs))
                digest.update(bytes(table))
                count += 1
        print(f"full_catalog_round_trips={count} full_tables_sha256={digest.hexdigest()}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("--samples", type=int, default=5000)
    parser.add_argument("--seed", type=int, default=530_803)
    parser.add_argument("--audit-catalog", action="store_true", help="round-trip every encoded class")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    catalog = ClassList(args.catalog)
    if args.audit_catalog:
        catalog.audit()
    rng = random.Random(args.seed)
    seen = set()
    for j in range(args.samples):
        weights = [SIZE * rng.randint(1, 10**6) + (1 << i) for i in range(len(catalog.edges))]
        table = catalog.table(weights)
        seen.add(catalog.lookup(table))
        if j == 0:
            try:
                catalog.lookup(table[:-1] + (0,))
            except ValueError as err:
                assert str(err) == "full table absent from catalog"
            else:
                raise AssertionError("corrupted winner on the full retained set was accepted")
    print(f"seed={args.seed} independent_integer_vectors={args.samples} "
          f"distinct_classes={len(seen)} hit_orbits={len({i for i, _ in seen})}")
    print(f"all {SIZE} winners matched for each vector; corrupted full-set winner rejected; rc=0")


if __name__ == "__main__":
    main()
