#!/usr/bin/env python3
"""Exact rank certificates for L(K5), with replay of the census strata and Petersen samples."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import random
from struct import pack
import sys
from time import process_time_ns

import numpy as np

if not __debug__:
    raise SystemExit("run without -O so that the certificate checks execute")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import petersen as p
import petersen_enum as enum

N = p.N
SIZE = 1 << N
STRIDES = tuple(3 ** j for j in range(N))
CENSUS = HERE / 'logs' / 'petersen_census.log'
VALIDATION_GROUPS = (2, 5, 8, 11, 14, 17, 19, 21, 24, 27)
TWO = Fraction(2)


class RankCertifier:
    """The unordered two-copy sum of girth5.root_values, grouped for integer reduction."""

    def __init__(self):
        self.masks = np.arange(SIZE)
        ternary = np.array([sum(step for j, step in enumerate(STRIDES) if mask >> j & 1)
                            for mask in range(SIZE)])
        x, y = np.triu_indices(SIZE)
        pattern = ternary[x] + ternary[y]
        counts = np.bincount(pattern)  # unweighted integer counts
        assert len(counts) == 3 ** N and np.all(counts > 0) and np.all(SIZE % counts == 0)
        order = np.argsort(pattern, kind='stable')
        self.x, self.y = x[order], y[order]
        self.union = (self.x | self.y).astype(np.uint16)
        self.starts = np.cumsum(counts) - counts
        self.scale = (SIZE // counts).astype(np.int32)
        self.popcount = np.array([mask.bit_count() for mask in range(SIZE)], dtype=np.uint8)

    def root_values(self, table):
        """Return the 3^10 coefficients of S multiplied by 1024, in little-endian ternary order."""
        f = np.asarray(table)
        if (f.shape != (SIZE,) or f.dtype.kind not in 'iu' or np.any(f < 0)
                or np.any(f >= SIZE)):
            raise ValueError('expected 1024 integer winner masks on ten edges')
        f = f.astype(np.uint16, copy=False)
        if np.any((self.masks & f) != f):
            raise ValueError('a winner contains an unretained edge')
        pivots = np.zeros(SIZE, dtype=np.uint16)
        for j in range(N):
            bit = 1 << j
            pivots |= f[self.masks | bit] & bit
        terms = self.popcount[pivots[self.x] & pivots[self.y] & self.union]
        sums = np.add.reduceat(terms, self.starts, dtype=np.int32)
        return sums * self.scale  # <= N * SIZE, also bounds every partial sum

    @staticmethod
    def decide(table, witness, values, bound=TWO):
        """Certify by square subtraction, or use the accepted exact fallback on the original tensor."""
        bound = Fraction(bound)
        if int(values[-1]) * bound.denominator > SIZE * bound.numerator:
            value = Fraction(int(values[-1]), SIZE)
            assert p.cert.direct_value(table, [Fraction(1)] * N) == value > bound
            print(f'VIOLATION at full retention: S={value} bound={bound} witness={witness}')
            return 'violation'

        # The residual only decreases positive endpoint entries towards zero. For unusually large
        # rational bounds use Python integers from the start of the slack calculation.
        limit = SIZE * (abs(bound.numerator) + N * bound.denominator)
        dtype = np.int64 if limit <= np.iinfo(np.int64).max else object
        slack = SIZE * bound.numerator - values.astype(dtype) * bound.denominator
        negative = np.flatnonzero(slack < 0)
        if not len(negative):
            return 'root'
        for index in negative:
            i = int(index)
            deficit = -slack[i]
            for step in STRIDES:
                if i // step % 3 == 1 and min(slack[i - step], slack[i + step]) >= deficit:
                    # Subtract deficit * (1-2t)^2 times the other nine Bernstein basis factors.
                    slack[i - step] -= deficit
                    slack[i + step] -= deficit
                    slack[i] = 0
                    break
            else:
                ok, _, grid = p.check_boxes(table, witness, values.tolist(), bound)
                return grid if ok else 'violation'
        assert np.all(slack >= 0)
        return 'squares'


def census_rows():
    rows = []
    digest = sha256()
    for line in CENSUS.read_text().splitlines():
        if line[:1].isdigit():
            order, group, classes, _ = line.split()
            assert int(order) == len(rows) and int(classes) > 0
            rows.append((int(group), int(classes)))
            digest.update(f'{order} {group} {classes}\n'.encode())
    assert len(rows) == 4524 and sum(n for _, n in rows) == 3650968
    assert digest.hexdigest() == 'c0f2065009d2307e833e3c8c4e9a7000c7e31490883300760a3f87f45bdc7a5b'
    return rows


def witnesses(stars, group):
    """Yield every leaf of the Petersen sign search, exposing its witness instead of sampling one."""
    base, pairs, initial = enum.comparisons(stars)
    assert len(pairs) == group
    signs = [p.cert.row(s, t, N) for s, t in pairs]
    excluded = [[] for _ in signs]
    lp_stats = Counter()

    def visit(j, rows, weights):
        if j == len(signs):
            assert all(enum.dot(r, weights) > 0 for r in rows)
            yield weights
            return
        row = signs[j]
        score = enum.dot(row, weights)
        assert score != 0
        opposite = tuple(-a for a in row)
        keep, flip = (row, opposite) if score > 0 else (opposite, row)
        yield from visit(j + 1, rows + (keep,), weights)
        trial = rows + (flip,)
        active = frozenset(trial[len(base):])
        if any(core <= active for core in excluded[j]):
            return
        other, support = enum.feasible(trial, lp_stats)
        if other is None:
            # The other rows of this exact infeasibility certificate are common to the whole order.
            core = frozenset(trial[i] for i in support if i >= len(base))
            assert flip in core
            excluded[j].append(core)
        else:
            yield from visit(j + 1, trial, other)

    yield from visit(0, tuple(base), initial)


def build_table(stars, weights, options):
    order = sorted(range(N), key=weights.__getitem__, reverse=True)
    assert enum.star_orders(p.EDGES[i] for i in order) == stars
    table = p.cert.alpha.rule(p.PETERSEN, weights)
    p.check_table(options, table, weights, False)
    return table


def measure(kernel, table, witness, stats, reference=None):
    start = process_time_ns()
    values = kernel.root_values(table)
    method = kernel.decide(table, witness, values)
    stats['fast_ns'] += process_time_ns() - start
    if reference is not None:
        start = process_time_ns()
        old = p.cert.root_values(reference, table)
        ok, _, _ = p.check_boxes(table, witness, old, TWO)
        stats['reference_ns'] += process_time_ns() - start
        assert np.array_equal(values, old), 'root tensors disagree'
        assert ok == (method != 'violation'), 'whole-cube verdicts disagree'
    if method == 'violation':
        raise ValueError(f'rank bound violated by witness {witness}')
    stats[method] += 1
    stats['classes'] += 1


def timing(stats):
    n = stats['classes']
    out = (f"classes={n} root={stats['root']} squares={stats['squares']} "
           f"midpoints={stats['midpoints']} adaptive={stats['adaptive']} "
           f"fast_cpu_s={stats['fast_ns']/1e9:.4f} fast_ms={stats['fast_ns']/n/1e6:.4f}")
    if stats['reference_ns']:
        out += (f" reference_cpu_s={stats['reference_ns']/1e9:.4f} "
                f"reference_ms={stats['reference_ns']/n/1e6:.4f} "
                f"speedup={stats['reference_ns']/stats['fast_ns']:.2f}")
    return out


def complete_order(i, rows, stars, kernel, options, reference):
    group, expected = rows[i]
    start = process_time_ns()
    weights = list(witnesses(stars[i], group))
    enum_ns = process_time_ns() - start
    assert len(weights) == expected, (i, len(weights), expected)
    stats, seen, digest = Counter(), set(), sha256()
    for w in weights:
        start = process_time_ns()
        table = build_table(stars[i], w, options)
        stats['table_ns'] += process_time_ns() - start
        bits = pack('<1024H', *table)
        assert bits not in seen, f'duplicate rule in order {i}'
        seen.add(bits)
        digest.update(bits)
        measure(kernel, table, w, stats, reference)
    print(f"order={i} k={group} {timing(stats)} dfs_cpu_s={enum_ns/1e9:.4f} "
          f"table_cpu_s={stats['table_ns']/1e9:.4f} sha256={digest.hexdigest()}", flush=True)
    return stats


def validate(rows, stars, kernel, options):
    reference = p.cert.split_patterns(N)
    selected = [min((n, i) for i, (k, n) in enumerate(rows) if k == group)[1]
                for group in VALIDATION_GROUPS]
    generic = Counter()
    for i in selected:
        generic.update(complete_order(i, rows, stars, kernel, options, reference))
    assert len(selected) >= 10 and generic['classes'] >= 2000
    print(f'complete_orders={len(selected)} {timing(generic)}', flush=True)
    total = generic.copy()
    sample_lines = (HERE / 'logs' / 'petersen_sample.log').read_text().splitlines()
    for mode, family in enumerate(('max_a', 'edge_first')):
        stats, digest = Counter(), sha256()
        rules = p.cert.sample_rules(p.PETERSEN, 256, random.Random(1060 + mode), mode)
        for table, witness in rules:
            p.check_table(options, table, witness, mode)
            digest.update(pack('<1024H', *table))
            measure(kernel, table, witness, stats, reference)
        prefix = f'{family} tables_checked=256 sha256={digest.hexdigest()} '
        assert stats['classes'] == 256 and any(line.startswith(prefix) for line in sample_lines)
        print(f'family={family} {timing(stats)} sha256={digest.hexdigest()}', flush=True)
        total.update(stats)
    print(f'AGREEMENT {timing(total)} coefficients_compared={total["classes"] * 3**N} '
          'tensor_mismatches=0 verdict_mismatches=0', flush=True)


def project(rows, stars, kernel, options):
    """Uniform class ranks without replacement within every unresolved-comparison group."""
    reference = p.cert.split_patterns(N)
    groups = defaultdict(list)
    for i, (k, _) in enumerate(rows):
        groups[k].append(i)
    fast_s = table_s = 0.0
    sample_total = 0
    print('stratified sample: up to 8 classes per k, uniform without replacement; seed=530')
    for k, ids in sorted(groups.items()):
        population = sum(rows[i][1] for i in ids)
        ranks = sorted(random.Random(f'petersen-fast:530:{k}').sample(
            range(population), min(8, population)))
        stats, offset, digest = Counter(), 0, sha256()
        for i in ids:
            stop = offset + rows[i][1]
            wanted = {r - offset for r in ranks if offset <= r < stop}
            offset = stop
            if not wanted:
                continue
            for j, w in enumerate(witnesses(stars[i], k)):
                if j in wanted:
                    start = process_time_ns()
                    table = build_table(stars[i], w, options)
                    stats['table_ns'] += process_time_ns() - start
                    measure(kernel, table, w, stats, reference)
                    digest.update(pack('<II1024H', i, j, *table))
                    wanted.remove(j)
                    if not wanted:
                        break
            assert not wanted, f'sampled class missing in order {i}'
        n = stats['classes']
        assert n == len(ranks) and offset == population
        cert_cost = population * stats['fast_ns'] / (n * 1e9)
        table_cost = population * stats['table_ns'] / (n * 1e9)
        print(f'k={k} population={population} {timing(stats)} projected_cert_s={cert_cost:.1f} '
              f'projected_table_s={table_cost:.1f} sha256={digest.hexdigest()}', flush=True)
        fast_s += cert_cost
        table_s += table_cost
        sample_total += n
    # Use the elapsed worker CPU of the accepted complete enumeration, before per-leaf table checks.
    dfs_s = sum(float(line.split()[3]) for line in CENSUS.read_text().splitlines() if line[:1].isdigit())
    total_s = fast_s + table_s + dfs_s
    print(f'PROJECTION groups={len(groups)} sampled={sample_total} population={sum(n for _, n in rows)} '
          f'certificate_cpu_s={fast_s:.1f} certificate_core_h={fast_s/3600:.3f} '
          f'table_cpu_s={table_s:.1f} census_dfs_cpu_s={dfs_s:.1f} '
          f'total_cpu_s={total_s:.1f} total_core_h={total_s/3600:.3f} '
          'tensor_mismatches=0 verdict_mismatches=0', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('validate', help='time both checkers on complete orders and the accepted 512 samples')
    sub.add_parser('project', help='estimate cost using all 32 census groups')
    sub.add_parser('negative', help='replay the 199/100 regression (expected exit 1)')
    run = sub.add_parser('orders', help='certify all classes for a half-open range of census star-order IDs')
    run.add_argument('first', type=int)
    run.add_argument('stop', type=int)
    args = parser.parse_args()
    kernel = RankCertifier()
    options = p.largest_matchings()
    if args.command == 'negative':
        table, w = next(p.cert.sample_rules(p.PETERSEN, 1, random.Random(1060), False))
        p.check_table(options, table, w, False)
        bound = Fraction(199, 100)
        method = kernel.decide(table, w, kernel.root_values(table), bound)
        assert method == 'violation'
        interior = p.cert.direct_value(table, [Fraction(999, 1000)] * N)
        assert interior == p.cert.alpha.S_exact(p.PETERSEN, table, [999] * N, 1000) > bound
        print(f'interior pi=(999/1000)^10 S={interior} > {bound}')
        return 1
    rows = census_rows()
    stars = enum.orientations()
    assert len(stars) == len(rows)
    if args.command == 'validate':
        validate(rows, stars, kernel, options)
    elif args.command == 'project':
        project(rows, stars, kernel, options)
    else:
        if not 0 <= args.first < args.stop <= len(rows):
            parser.error(f'require 0 <= first < stop <= {len(rows)}')
        stats = Counter()
        for i in range(args.first, args.stop):
            stats.update(complete_order(i, rows, stars, kernel, options, None))
        print(f'CERTIFIED orders=[{args.first},{args.stop}) {timing(stats)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
