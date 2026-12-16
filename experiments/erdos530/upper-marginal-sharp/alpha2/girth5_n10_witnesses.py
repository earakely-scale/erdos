#!/usr/bin/env python3
"""Recover the ten omitted-axis slack coefficients from direct rank values."""
import ast
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import girth5_n10 as survey


def rank_numerator(pivots, m):
    """Return 4^(2n+2) times S_f(m/4), allowing boundary retentions."""
    outcomes = [(0, 1)]
    for v, k in enumerate(m):
        absent = [(x, w * (4 - k)) for x, w in outcomes] if k < 4 else []
        present = [(x | (1 << v), w * k) for x, w in outcomes] if k else []
        outcomes = absent + present
    gamma = [0] * len(m)
    for x, weight in outcomes:
        for v in pivots[x]:
            gamma[v] += weight
    return sum(k * (8 - k) * g**2 for k, g in zip(m, gamma))


def interpolated_slack(f, omitted, path, index):
    n = survey.N
    assert 0 <= omitted < n and 0 <= index < 3**n
    sides = dict(path)
    assert len(sides) == len(path) and omitted not in sides
    assert all(0 <= v < n and side in (0, 1) for v, side in path)
    weights = []
    for v in range(n):
        digit = (index // 3**v) % 3
        if v not in sides and v != omitted:
            assert digit != 1  # endpoint survives the remaining midpoint cut
        lo, hi = (2 * sides[v], 2 * sides[v] + 2) if v in sides else (0, 4)
        if digit == 1:
            weights.append([(lo, -1), ((lo + hi) // 2, 4), (hi, -1)])
        else:
            weights.append([(lo if digit == 0 else hi, 1)])

    # By definition v is a pivot at X when v belongs to f(X union {v}).
    pivots = [[v for v in range(n) if f[x | (1 << v)] & (1 << v)] for x in range(1 << n)]
    total = 0
    for terms in product(*weights):
        m, signs = zip(*terms)
        total += prod(signs) * rank_numerator(pivots, m)
    middle_digits = sum(len(w) == 3 for w in weights)
    return 2 - Fraction(total, 2**middle_digits * 4**(2 * n + 2))


def verify(log):
    lines = log.read_text().splitlines()
    header = next(s for s in lines if s.startswith("mode="))
    seed = int(re.search(r"\bseed=(-?\d+)", header).group(1))
    rows = {r["graph"]: r for r in (json.loads(s) for s in lines if s.startswith("{"))}
    tables = {}
    checked = []
    for line in lines:
        if not line.startswith("omitted="):
            continue
        match = re.fullmatch(r"omitted=(\d+) graph=(\d+) H=(\S+) family=(\w+) rule=(\d+) "
                             r"witness=(.*?) path=(.*?) index=(\d+) slack=(\S+)", line)
        axis, graph, code, family, j, witness, path, index, slack = match.groups()
        v, i, rule = int(axis), int(graph), int(j)
        row = rows[i]
        assert row["H"] == code and row[family]["omit_fail_masks"][j] & (1 << v)
        if i not in tables:
            tables[i] = survey.replay_tables(row, 12172, seed)
        f, expected_witness = tables[i][family][rule]
        assert ast.literal_eval(witness) == expected_witness
        recovered = interpolated_slack(f, v, ast.literal_eval(path), int(index))
        assert recovered == Fraction(slack) < 0
        print(f"omitted={v} graph={i} family={family} rule={rule} interpolated_slack={recovered}")
        checked.append(v)
    assert sorted(checked) == list(range(survey.N))
    print("All ten midpoint obstructions verified by direct interpolation.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "logs/girth5_n10_omissions.log")
