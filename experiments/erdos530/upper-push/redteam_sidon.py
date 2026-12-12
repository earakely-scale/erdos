#!/usr/bin/env python3
"""Red-team attack A2 on the upper-push claim: exact largest Sidon subsets of
random q-hosts.

The claim (NOTES.md) is that a Bernoulli-q subset R of [1, M] has, with high
probability as M -> oo at fixed q, largest Sidon subset at most
(sqrt(d(q)) + o(1)) sqrt(M) = (sqrt((2 + q^3)/3) + o(1)) sqrt(|R|).

For each (M, q, seed) this script draws R with random.Random(seed), finds a
largest Sidon subset of R exactly with the SAT solver CaDiCaL (a model at size
F is checked to be Sidon in Python; UNSAT at F + 1 proves optimality), and
prints F, F/sqrt(|R|), F/sqrt(qM) and the claimed limit sqrt((2+q^3)/3).  It also
prints the q = 1 value F([M]) / sqrt(M) from the known optimal Golomb rulers, as
the finite-size baseline.

Run: python3 -B redteam_sidon.py M q_num q_den seed [seed ...]
     (CADICAL env var overrides the solver path; per-call limit CADICAL_T secs)
"""
import math
import os
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as F

CADICAL = os.environ.get("CADICAL", "/opt/lean/v4.33.1/bin/cadical")
TLIM = int(os.environ.get("CADICAL_T", "120"))

# Optimal Golomb ruler lengths G(k) for k marks (k = 1..28), standard table.
GOLOMB = [0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151, 177, 199,
          216, 246, 283, 333, 356, 372, 425, 480, 492, 553, 585]


def golomb_F(M):
    """Largest Sidon subset of [1, M] (valid while G(k) table covers M)."""
    k = max(i + 1 for i, g in enumerate(GOLOMB) if g <= M - 1)
    if k == len(GOLOMB):
        raise ValueError("M beyond table")
    return k


def is_sidon(S):
    seen = set()
    S = sorted(S)
    for i, a in enumerate(S):
        for b in S[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def greedy_lb(R, rng, tries=200):
    best = []
    for _ in range(tries):
        order = R[:]
        rng.shuffle(order)
        S, sums = [], set()
        for x in order:
            new = {x + y for y in S} | {2 * x}
            if len(new) == len(S) + 1 and not (new & sums):
                S.append(x)
                sums |= new
        if len(S) > len(best):
            best = S
    return sorted(best)


def conflict_clauses(R):
    var = {x: i + 1 for i, x in enumerate(R)}
    by_sum = {}
    for i, a in enumerate(R):
        for b in R[i:]:
            by_sum.setdefault(a + b, []).append((a, b))
    clauses = []
    for pairs in by_sum.values():
        for i in range(len(pairs)):
            for j in range(i + 1, len(pairs)):
                lits = {-var[pairs[i][0]], -var[pairs[i][1]], -var[pairs[j][0]], -var[pairs[j][1]]}
                clauses.append(sorted(lits))
    return var, clauses


def at_least(xs, k, nxt):
    """Sinz sequential counter: s[i][j] <-> at least j of xs[:i] true (one direction)."""
    n = len(xs)
    clauses = []
    s = [[None] * (k + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, k + 1):
            if j > i:
                continue
            s[i][j] = nxt
            nxt += 1
    for i in range(1, n + 1):
        for j in range(1, k + 1):
            if s[i][j] is None:
                continue
            prev_same = s[i - 1][j] if i - 1 >= j else None
            prev_less = s[i - 1][j - 1] if j > 1 else "T"
            # s[i][j] -> prev_same or x_i
            c = [-s[i][j], xs[i - 1]]
            if prev_same is not None:
                c.append(prev_same)
            clauses.append(c)
            # s[i][j] -> prev_same or prev_less
            if prev_less != "T":
                c = [-s[i][j], prev_less]
                if prev_same is not None:
                    c.append(prev_same)
                clauses.append(c)
    clauses.append([s[n][k]])
    return clauses, nxt


def sat_size(R, var, base, k):
    if k > len(R):
        return "unsat", None
    xs = [var[x] for x in R]
    card, nv = at_least(xs, k, len(R) + 1)
    clauses = base + card
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        fh.write(f"p cnf {nv - 1} {len(clauses)}\n")
        for c in clauses:
            fh.write(" ".join(map(str, c)) + " 0\n")
        path = fh.name
    try:
        out = subprocess.run([CADICAL, "-q", "-t", str(TLIM), path],
                             capture_output=True, text=True).stdout
    finally:
        os.unlink(path)
    if "s UNSATISFIABLE" in out:
        return "unsat", None
    if "s SATISFIABLE" in out:
        vals = set()
        for line in out.splitlines():
            if line.startswith("v "):
                vals |= {int(t) for t in line.split()[1:] if int(t) > 0}
        S = sorted(x for x in R if var[x] in vals)
        assert len(S) >= k and is_sidon(S), "solver model is not a Sidon set of size k"
        return "sat", S
    return "unknown", None


def run(M, q, seed):
    rng = random.Random(seed)
    R = [x for x in range(1, M + 1) if rng.random() < q]
    best = greedy_lb(R, random.Random(seed + 10**6))
    assert is_sidon(best)
    var, base = conflict_clauses(R)
    status = "exact"
    while True:
        st, S = sat_size(R, var, base, len(best) + 1)
        if st == "sat":
            best = S
            continue
        if st == "unknown":
            status = "lower bound (solver timeout)"
        break
    Fq = len(best)
    claim = math.sqrt((2 + q ** 3) / 3)
    print(f"M={M} q={q} seed={seed} |R|={len(R)} F={Fq} ({status}) "
          f"F/sqrt|R|={Fq / math.sqrt(len(R)):.4f} F/sqrt(qM)={Fq / math.sqrt(q * M):.4f} "
          f"claimed limit {claim:.4f} witness={best}", flush=True)
    return Fq, len(R), status


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    M = int(sys.argv[1])
    if not 2 <= M <= GOLOMB[-1]:
        sys.exit(f"M must lie in [2, {GOLOMB[-1]}] (range of the Golomb baseline table)")
    if int(sys.argv[3]) <= 0 or not 0 < F(int(sys.argv[2]), int(sys.argv[3])) <= 1:
        sys.exit("need 0 < q_num/q_den <= 1")
    q = float(F(int(sys.argv[2]), int(sys.argv[3])))
    seeds = [int(s) for s in sys.argv[4:]]
    F1 = golomb_F(M)
    print(f"baseline q=1: F([1,{M}])={F1} (optimal Golomb ruler table) F/sqrt(M)={F1 / math.sqrt(M):.4f}",
          flush=True)
    vals = [run(M, q, s) for s in seeds]
    mean = sum(v[0] for v in vals) / len(vals)
    print(f"summary M={M} q={q}: mean F={mean:.3f} mean F/sqrt(qM)={mean / math.sqrt(q * M):.4f} "
          f"normalised by baseline={mean / math.sqrt(q * M) / (F1 / math.sqrt(M)):.4f} "
          f"claimed limit {math.sqrt((2 + q ** 3) / 3):.4f}", flush=True)


if __name__ == "__main__":
    main()
