"""Exact grid certificates for the two cover rows in NOTES.md.

Run without -O. NumPy proposes charges and indexes tables. Python integers and
Fractions construct the tables and verify every charge used in a certificate.
"""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
prior = run_path(str(HERE.parent / "upper-new-cover" / "check.py"))
M0 = prior["M0"]
AMBIGUOUS = prior["AMBIGUOUS"]
MASS_ERROR = prior["MASS_ERROR"]
COUNT_ERROR = prior["COUNT_ERROR"]
SCALE = 2**24
MESH = 24
WIDTH = 5
BETA = Q(3, 10)
S = Q(7999, 1000)
K = Q(7)
HEIGHTS = (1000, 650, 463, 330, 228, 146, 77, 16, 0)
MARGIN = Q(1, 1000)


def profile_table():
    half = MESH // 2
    assert MESH % 2 == 0 and HEIGHTS[-1] == 0
    assert all(1000 >= a >= b >= 0 for a, b in zip(HEIGHTS, HEIGHTS[1:]))
    values = [a*(half-j) + b*j
              for a, b in zip(HEIGHTS, HEIGHTS[1:]) for j in range(half)]
    return values + [0], 1000*half


def project_simplex(values, mass):
    """Find the additive threshold for nonnegative entries of the chosen mass."""
    level = (values.sum() - mass) / len(values)
    for _ in range(20):
        active = values > level
        next_level = (values[active].sum() - mass) / active.sum()
        if next_level - level < 1e-14:
            break
        level = next_level
    return np.maximum(0, values - level)


class Grid:
    def __init__(self, R):
        self.R = R
        self.span = WIDTH*MESH
        self.n = R*MESH + 1
        self.nodes = np.arange(self.n)
        profile, self.profile_scale = profile_table()
        self.strip = len(profile)-1
        assert 2*(self.span + self.strip) < R*MESH
        distances = (min(j, self.n-1-j) for j in range(self.n))
        self.psi = [profile[d] if d <= self.strip else 0 for d in distances]
        self.envelope = [profile[0], profile[0], *profile]
        self.slope = (1-BETA)*MESH / self.span**2
        self.diagonal = BETA*MESH
        self.wd = lcm(self.slope.denominator, self.diagonal.denominator)
        self.weights = [self.slope*(self.span-d) + (self.diagonal if d == 0 else 0)
                        for d in range(self.span+1)]
        assert (2*sum(self.weights) - self.weights[0])/MESH == 1
        self.kernel = np.asarray(self.weights[:0:-1] + self.weights, dtype=float)

    @lru_cache(maxsize=None)
    def scores(self, low_center):
        """Floor every grid score times SCALE. The last column pays full W."""
        F = self.profile_scale
        den = 2*self.wd*F*S.denominator
        table = []
        for weight in self.weights:
            w = int(weight*self.wd)
            assert Q(w, self.wd) == weight
            factor = S.numerator*SCALE*w
            row = [factor*(F+low_center-h)//den for h in self.envelope]
            row.append(factor*(2*F)//den)
            table.append(row)
        # Conversion is exact. Subsequent operations on this table are lookups.
        return np.array(table, dtype=np.int64)

    def propose(self, scores, start):
        """Accelerated projected gradient. The exact test below judges the result."""
        z = scores.astype(float)/SCALE
        a = start
        y = a
        momentum = (1-np.sqrt(float(BETA)))/(1+np.sqrt(float(BETA)))
        for _ in range(42):
            gradient = np.convolve(y, self.kernel, 'same') + z
            b = project_simplex(y-gradient/MESH, self.R-1)
            if np.max(np.abs(b-a)) < 2e-11:
                return b
            y = b + momentum*(b-a)
            a = b
        return a

    def integer_product(self, charges):
        return prior["tent_product"](charges, self.span, int(self.wd*self.slope),
                                     int(self.wd*self.diagonal))

    def required_scores(self, a, cost):
        """Minimum integer scores giving strict 2*A*l - energy > cost."""
        charges = [round(float(x)*SCALE) for x in a]
        product = self.integer_product(charges)
        energy = Q(sum(x*y for x, y in zip(charges, product)), self.wd*SCALE**2)
        assert energy >= 0
        level = (cost + energy) / (2*(self.R-1-MASS_ERROR))
        assert level > 0
        target = (level*self.wd*SCALE).__floor__() + 1
        # product[j]/(wd*SCALE) + scores[j]/SCALE must exceed level.
        return np.array([(target-p+self.wd-1)//self.wd for p in product], dtype=np.int64)

    def check_center(self, i):
        low = min(self.psi[max(i-1, 0):i+2])
        table = self.scores(low)
        d = np.minimum(abs(self.nodes-i), self.span)
        cost = self.R + COUNT_ERROR + MARGIN
        neutral = table[d, len(self.envelope)-1]
        initial = self.propose(neutral, np.full(self.n, (self.R-1)/self.n))
        initial_req = self.required_scores(initial, cost)
        assert np.all(neutral >= initial_req), (self.R, i, "neutral")

        # The isometry sends the center into the host, so the peak is on the
        # exterior side of the center. Test each block jointly, subdividing
        # until a single charge certifies all its integer peak positions.
        passed = 0
        radius = self.span+len(self.envelope)
        for sign in (-1, 1):
            lo, hi = (i-radius, i) if sign == 1 else (i, i+radius)
            stack = [(lo, hi, initial, initial_req)]
            while stack:
                lo, hi, a, required = stack.pop()
                if sign == 1:
                    first, last = self.nodes-hi, self.nodes-lo
                else:
                    first, last = lo-self.nodes, hi-self.nodes
                column = np.clip(first, 0, len(self.envelope)-1)
                column[last < 0] = len(self.envelope)
                scores = table[d, column]
                if np.all(scores >= required):
                    passed += 1
                    continue

                # Wide blocks can be split immediately. All terminal blocks
                # must pass the same integer inequality, including singletons.
                if hi-lo <= MESH:
                    a = self.propose(scores, a)
                    required = self.required_scores(a, cost)
                    if np.all(scores >= required):
                        passed += 1
                        continue
                if lo == hi:
                    raise ArithmeticError(f"uncertified R={self.R}, center={i}, "
                                          f"peak={lo}, orientation={sign}")
                mid = (lo+hi)//2
                stack.extend(((lo, mid, a, required), (mid+1, hi, a, required)))
        return passed


def check_cover_constants(grid):
    R = grid.R
    size, bmax, heavy, discard = ((5, Q(1, 3), 18, 183) if R == 32
                                  else (2, Q(1, 10), 12, 49))
    assert 0 < BETA < 1
    assert M0 == 2**240 and M0 >= 10**14*R**2
    assert (S+AMBIGUOUS)/R + Q(1, M0) < bmax
    assert (3*bmax*(1+bmax))**2*R < heavy**4*AMBIGUOUS
    assert Q(32*size*R, 2**30) < MASS_ERROR
    assert S - 1 + AMBIGUOUS + Q(R, M0) < K
    edges, quads = size*Q(101, 200), size*Q(101, 100)**3
    assert (13*edges/2**180 + Q(6, 2**90) + 48*quads/2**120
            + Q(2, 2**210) + 4*heavy*edges) < discard
    assert R**2*grid.weights[0]*(Q(1, M0) + Q(2*discard, 2**30)) < COUNT_ERROR


def check_obstructions(grid):
    """Primal witnesses against the symmetric split and the candidate s=7."""
    i = MESH//2
    seed_nodes = range(1, grid.n-1)
    for s, transfer, ceiling in ((S, False, Q(319, 10)), (Q(7), True, Q(3199, 100))):
        # t=1/2, g(y)=y+1/24. All y and g(y) are in the host interval.
        scores = []
        for j in seed_nodes:
            difference = Q(grid.psi[i]-grid.psi[j+1], grid.profile_scale) if transfer else 0
            weight = grid.weights[min(abs(j-i), grid.span)]
            scores.append(s*weight*(1+difference)/2)
        rounded = np.array([(v*SCALE).__floor__() for v in scores], dtype=np.int64)
        a = grid.propose(rounded, np.full(grid.n-2, (grid.R-1)/(grid.n-2)))
        counts = [0, *(round(float(x)*SCALE) for x in a), 0]
        counts[counts.index(max(counts))] += (grid.R-1)*SCALE - sum(counts)
        assert min(counts) >= 0 and sum(counts) == (grid.R-1)*SCALE
        product = grid.integer_product(counts)
        energy = Q(sum(x*y for x, y in zip(counts, product)), grid.wd*SCALE**2)
        value = energy + 2*sum(v*counts[j] for j, v in zip(seed_nodes, scores))/SCALE
        assert value < ceiling < grid.R
        split = "endpoint" if transfer else "symmetric"
        print(f"R=32 {split} split at s={s}, primal value < {ceiling}", flush=True)


def check_deletion(R):
    rows = {
        32: [(256, "0.037380", "0.000369", 80), (360, "0.036925", "0.000006", 78)],
        100: [(256, "0.010120", "0.000115", 202), (360, "0.010008", "0.0000025", 200)],
    }
    sigma = Q(1, R)
    b = K*sigma
    size = 5 if R == 32 else 2
    lambda_min = Q(4, 10**6)
    crossover = b/96
    assert 0 < lambda_min < crossover < Q(1, 100) and 1+b < 2
    log2_hi = Q(7, 10)
    assert 1 + log2_hi + log2_hi**2/2 + log2_hi**3/6 > 2
    for power, deletion, tail, denominator in rows[R]:
        delta, z = Q(deletion), Q(tail)
        q = 1-delta
        assert Q(1, 2) < q < 1 and 0 < z <= 2*(1+b)*delta
        m0 = 2**power
        log_m = power*log2_hi
        assert 3240000*R < 1024**3 and (2*log_m)**4 < 4096**3
        init = Q(2*1024*4096, 2**(power//3)) + 2*log_m/m0
        record = Q(32*size, 2**(power//8))*(1+(Q(power, 8)-5)*log2_hi)
        graphs = Q(24, 2**(5*power//32))*(1+5*log_m/16)
        assert init + record + graphs + 3*log_m/m0 < z**2/(4*(1+b)*delta)

        fingerprints = Q(64, 2**(5*power//32))
        interval_error = Q(52, 2**(power//8))
        high = q + q**2*interval_error + 96*q*delta*lambda_min
        middle = q + q*(96*delta-q)*crossover
        assert fingerprints + max(high, middle) + z < 1-sigma
        assert (1-sigma)**2 < q*(1-Q(1, denominator))**2
        print(f"R={R}, N >= 2^{2*power}, strict saving 1/{denominator}", flush=True)

    if R == 32:
        # At the first admissible cover threshold use the original interval
        # refinement, with 96*m^(3/4)*log(m) transcripts in the exponent.
        power = 240
        m0 = 2**power
        log_m = power*log2_hi
        delta, z = Q("0.040490"), Q("0.000739")
        q = 1-delta
        assert Q(1, 2) < q < 1 and 0 < z <= 2*(1+b)*delta
        initial_and_mode = Q(2*1024*4096, 2**80) + 5*log_m/m0
        record = Q(32*size, 2**30)*(1+25*log2_hi)
        assert initial_and_mode + record + 96*log_m/2**60 < z**2/(4*(1+b)*delta)
        mean = Q(64, 2**60) + q**2*(1+Q(52, 2**30)) + q*delta*(1+b)
        assert mean + z < 1-sigma
        assert (1-sigma)**2 < q*Q(90, 91)**2
        print("R=32, N >= 2^480, strict saving 1/91", flush=True)

        lo, hi = Q("0.96308683"), Q("0.96308684")

        def polynomial(q):
            return 679*q**2 - 3744*q + 2976

        assert polynomial(lo) > 0 > polynomial(hi)
        assert hi + 96*(1-lo)*lambda_min < 1-sigma
        assert Q("0.98714054")**2*hi < (1-sigma)**2 < Q("0.98714056")**2*lo


def main():
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=(32, 100))
    parser.add_argument("--centers", type=int, nargs=2, metavar=("FIRST", "LAST"))
    args = parser.parse_args()
    for R in ([args.row] if args.row else [32, 100]):
        grid = Grid(R)
        check_cover_constants(grid)
        check_deletion(R)
        if R == 32:
            check_obstructions(grid)
        first, last = args.centers or (0, R*MESH//2)
        if not 0 <= first <= last <= R*MESH//2:
            parser.error("centers must be in the half interval")
        blocks = 0
        for i in range(first, last+1):
            blocks += grid.check_center(i)
            if (i-first+1) % 100 == 0:
                print(f"R={R} checked through node {i}", flush=True)
        print(f"R={R} nodes {first}..{last}, {blocks} orientation/translation blocks, "
              f"all margins > {MARGIN}", flush=True)


if __name__ == "__main__":
    main()
