"""Check the integer allocation tables and the finite bounds in NOTES.md.

Python 3, NumPy and SciPy. Floating-point calculations only propose charges.
Run from any directory with OPENBLAS_NUM_THREADS=1 python3 -B check.py.
"""
import argparse
import json
from fractions import Fraction as Q
from math import ceil, floor, lcm
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.fft import irfft, next_fast_len, rfft

HERE = Path(__file__).resolve().parent
MESH = 16
TENT_MASSES = (4, 2, 7, 10, 5, 37, 10)  # percentages, plus 25% at width 1/16
WIDTH = MESH * len(TENT_MASSES)
DISP = np.arange(-WIDTH, WIDTH + 1, dtype=np.int64)
BAND_STARTS = (0, 12, 24, 40, 56, 80)
BAND = 2 * (np.searchsorted(BAND_STARTS, abs(DISP), side="right") - 1) + (DISP > 0)
HEIGHT = 2**14
CHARGE = 2**22
S = Q(6997, 1000)
MASS_DEN = 100000
COST = Q(1, 250)
SQUARE_LCM = lcm(*(h*h for h in range(1, len(TENT_MASSES) + 1)))
DEN = 100 * MESH * SQUARE_LCM


def integer_kernel():
    assert sum(TENT_MASSES) == 75
    d = np.arange(WIDTH + 1, dtype=np.int64)
    values = np.zeros_like(d)
    for h, mass in enumerate(TENT_MASSES, 1):
        values += mass * (SQUARE_LCM // h**2) * np.maximum(MESH*h - d, 0)
    values[0] += DEN * MESH // 4
    assert Q(int(values[0]), DEN) == Q(2929, 700)
    assert 2 * int(values.sum()) - int(values[0]) == DEN * MESH
    return values


WEIGHTS = integer_kernel()


def interpolate(knots, heights):
    """Use the floor of the linear interpolant. Each grid height is an integer."""
    knots = np.array(knots, dtype=np.int64)
    heights = np.array(heights, dtype=np.int64)
    assert knots[0] == 0 and np.all(np.diff(knots) > 0)
    assert heights.shape == (12, len(knots)) and np.all((0 <= heights) & (heights <= HEIGHT))
    x = np.arange(knots[-1] + 1, dtype=np.int64)
    left = np.searchsorted(knots, x, side="right") - 1
    right = np.minimum(left + 1, len(knots) - 1)
    return heights[:, left] + ((heights[:, right] - heights[:, left]) * (x - knots[left])
                                // np.maximum(1, knots[right] - knots[left]))


def interval_extrema(table, operation):
    """For each signed band and interval of grid indices, store its extremum."""
    size = table.shape[1]
    result = np.zeros((12, size, size), dtype=np.int16)
    for start in range(size):
        result[:, start, start:] = operation.accumulate(table[:, start:], axis=1)
    return result


class Allocation:
    def __init__(self, row):
        self.lo, self.hi = row["lo"], row["hi"]
        self.radius = row.get("rad")
        if self.radius is None:
            assert row["knots"][-1] == self.hi
            self.physical = interpolate(row["knots"], row["heights"])
        else:
            # One function of distance from each end of the overlap, with a shared tail.
            r = self.radius
            assert r > 0 and r % (MESH//2) == 0 and self.lo >= 2*r
            knots = np.arange(0, r+1, MESH//2)
            n = len(knots)-1
            heights = np.array(row["heights"], dtype=np.int64)
            assert heights.shape == (12, 2*n+1)
            self.physical = interpolate(knots, np.column_stack((heights[:, :n], heights[:, -1])))
            self.other = interpolate(knots, heights[:, n:])
            self.minimum = interval_extrema(self.other, np.minimum)
        self.maximum = interval_extrema(self.physical, np.maximum)

    def lower(self, center, lo, hi):
        """Bound all coefficients simultaneously for L in [lo,hi], with center <= lo."""
        i = center[:, None]
        j = i + DISP
        lo, hi = lo[:, None], hi[:, None]
        assert np.all((self.lo <= lo) & (i <= lo) & (lo <= hi) & (hi <= self.hi))
        cap = self.physical.shape[1] - 1
        start = np.clip(lo-j, 0, cap)
        end = np.clip(hi-j, 0, cap)
        partner = self.maximum[BAND, start, end].astype(np.int64)
        if self.radius is None:
            own = self.physical[BAND, i]
        else:
            r = self.radius
            own = np.where(i < r, self.physical[BAND, np.minimum(i,r)],
                           self.minimum[BAND, np.minimum(lo-i,r), np.minimum(hi-i,r)])
            # If j is near the other end, the partner is far from its physical end.
            partner = np.where(j < r, self.other[BAND, np.clip(j,0,r)], partner)
        return np.where(j > hi, 2*HEIGHT, HEIGHT + own - partner)


def tent_product(charges):
    """Integer matrix product via two window sums per tent."""
    def prefix(values):
        return np.pad(np.cumsum(values, axis=1), ((0, 0), (1, 0)))

    assert charges.shape[1] <= 1601 and np.all((0 <= charges) & (charges <= CHARGE))
    result = (DEN*MESH//4) * charges
    for h, mass in enumerate(TENT_MASSES, 1):
        span = MESH * h
        sums = prefix(np.pad(charges, ((0,0), (span-1,span-1))))
        windows = sums[:, span:] - sums[:, :-span]
        sums = prefix(windows)
        result += (mass*(SQUARE_LCM//h**2)) * (sums[:, span:] - sums[:, :-span])
    return result


class Grid:
    def __init__(self, R):
        assert R in (32, 100)
        self.R = R
        self.node_count = MESH * R + 1
        self.fft_size = next_fast_len(self.node_count + 2 * WIDTH)
        self.spectrum = rfft(np.r_[WEIGHTS[:0:-1], WEIGHTS]/DEN, self.fft_size)
        # Bound all signed int64 operations used by the exact check.
        assert self.node_count + 2 * WIDTH < 2048
        assert 2048 * WIDTH * CHARGE < 2**63
        assert DEN * MESH * CHARGE < 2**63
        self.score_factor = S * CHARGE / (2*HEIGHT)
        worst = int(WEIGHTS[0]) * self.score_factor.numerator * (2*HEIGHT)
        assert worst < 2**63
        assert worst//self.score_factor.denominator + DEN*MESH*CHARGE < 2**63

    def propose(self, scores):
        """Approximate the minimizer on the mass simplex by projected gradient."""
        a = np.full(scores.shape, (self.R - 1) / self.node_count)
        y = a
        for _ in range(24):
            product = irfft(rfft(y, self.fft_size)*self.spectrum, self.fft_size)
            v = y - (product[:, WIDTH:WIDTH+self.node_count] + scores) / MESH
            level = (v.sum(axis=1) - (self.R - 1)) / self.node_count
            for _ in range(8):
                active = v > level[:, None]
                new = ((v*active).sum(axis=1)-(self.R-1))/active.sum(axis=1)
                if np.max(new-level) < 1e-13:
                    break
                level = new
            b = np.maximum(0, v-new[:, None])
            y, a = b + (b-a)/3, b
        return np.rint(CHARGE*a).astype(np.int64)

    def bounds(self, center, coefficients):
        # scores / (DEN*CHARGE) is a lower bound on s times the node score.
        assert np.all((0 <= coefficients) & (coefficients <= 2*HEIGHT))
        j = center[:, None] + DISP
        r, k = np.nonzero((j >= 0) & (j < self.node_count))
        scale = self.score_factor
        scores = np.zeros((len(center), self.node_count), dtype=np.int64)
        scores[r, j[r,k]] = (WEIGHTS[abs(DISP[k])] * scale.numerator * coefficients[r,k]
                              // scale.denominator)
        charges = self.propose(scores.astype(float)/(DEN*CHARGE))
        product = tent_product(charges)
        level = (product + scores).min(axis=1)
        # The dot products and final comparisons use unbounded Python integers.
        energy = (charges.astype(object)*product.astype(object)).sum(axis=1)
        mass_num = (self.R-1)*MASS_DEN - 1
        denominator = MASS_DEN * DEN * CHARGE**2
        margins = []
        for node_min, cost in zip(level, energy):
            if node_min <= 0:
                margins.append(-denominator)
                continue
            bound = 2 * mass_num * int(node_min) * CHARGE - MASS_DEN * int(cost)
            margins.append(bound - self.R * denominator)
        return margins

    def check(self, row):
        profile = Allocation(row)
        lo, hi = profile.lo, profile.hi
        assert 0 <= lo <= hi < self.node_count
        todo = [(i, max(lo,i), hi) for i in range(hi+1)]
        denominator = MASS_DEN * DEN * CHARGE**2
        smallest = None
        covered = blocks = 0
        while todo:
            batch = todo[-48:]
            del todo[-len(batch):]
            centers, left, right = np.array(batch, dtype=np.int64).T
            bounds = self.bounds(centers, profile.lower(centers, left, right))
            for (i, low, high), value in zip(batch, bounds):
                if value*COST.denominator > COST.numerator*denominator:
                    smallest = value if smallest is None else min(value, smallest)
                    covered += high-low+1
                    blocks += 1
                elif low == high:
                    raise ArithmeticError(f"R={self.R}, L={low}, i={i}, "
                                          f"margin={value/denominator:.8f}")
                else:
                    mid = (low+high)//2
                    todo.extend([(i,low,mid), (i,mid+1,high)])
        assert covered == (hi-lo+1)*(lo+hi+2)//2
        return covered, blocks, Q(smallest, denominator)


def check_cover_constants(R):
    # The initial fingerprint and the incidence lemma have the same constants
    # as upper-new-cover. Only the size of the set of tested outsiders changes.
    size, bmax, heavy, discard = {32: (5, Q(1, 3), 18, 183),
                                  100: (2, Q(1, 10), 12, 49)}[R]
    power = 240
    m = 2**power
    eps = Q(1, 1250)
    assert m >= 2**240 and m >= 10**14 * R**2
    assert (S + eps)/R + Q(1,m) < bmax
    assert R*(3*bmax*(1+bmax))**2 < eps*heavy**4
    assert 32*size*R*Q(1,2**(power//8)) < Q(1,MASS_DEN)
    edges, quads = size*Q(101,200), size*Q(101,100)**3
    assert (4*heavy*edges + 13*edges*Q(1,2**(3*power//4))
            + Q(6,2**(3*power//8)) + 48*quads*Q(1,2**(power//2))
            + 2*bmax*Q(1,2**(7*power//8))) < discard
    w0 = Q(int(WEIGHTS[0]), DEN)
    error = R**2*w0*(Q(1,m) + Q(2*discard,2**(power//8)))
    upper_error = Q(1461 if R == 32 else 3819, 10**6)
    assert error < upper_error < COST
    assert S + eps - 1 + Q(R, m) < Q(2999, 500)
    print(f"R={R}, m >= 2^{power}, incidence error < {float(COST)}, K <= 2999/500")


def check_host():
    # The final test parameter changes. Both earlier passes, the transcript
    # count and the graph record bound are literally the accepted ones.
    prior = run_path(str(HERE.parent/"upper-threshold-k7"/"check.py"))
    R, kappa = 32, Q(31,32)
    gamma, tilt = Q(986629,10**6), Q(10003,10000)
    q = (kappa/gamma)**2
    N0 = ceil(q * 2**512)
    M0 = floor(N0 / q)
    assert Q(1, 2) < q < 1 and floor((N0-1)/q) < 2**512 == M0
    assert N0 <= 2**512
    residuals, count, old_width, record, alpha_max = prior["costs"](N0,q)
    assert residuals[0] < Q(-28, 1000) and residuals[1] < Q(-171, 1000)
    remainder = residuals[2] + prior["GRID_MARGIN"]
    assert remainder >= 0
    error = remainder * Q(int(WEIGHTS[0]), DEN) / prior["W0"]
    assert error < Q(262, 10**22) < COST
    cuts = prior["PASSES"][2]
    D, T, V = cuts.degree, cuts.triples, cuts.quadruples
    P = 2*D
    insert = Q(D+P,T) + Q(3*T+(P+3)*(D+P),V)
    before = (Q(1,D)+insert)/(1-insert)
    assert insert < 1 and R*before*prior["PASSES"][1].beta < Q(1,MASS_DEN)
    theta = 2*(cuts.beta*cuts.heavy/(cuts.heavy**2-2*cuts.beta))**2
    xi = prior["ROUNDING"]
    outsiders = S/R + theta + xi
    width = kappa + outsiders + xi
    assert 0 < S < prior["S"] and outsiders < cuts.beta
    assert width == old_width - (prior["S"]-S)/R
    assert width < Q("1.187406386") < 1 + Q(2999, 500*R) < 2
    lam0 = prior["LAMBDA0"]
    crossing = (width-1)/95
    assert 0 < lam0 < crossing < Q(1,100)
    # Both expressions are affine along the middle segment. The high corner
    # also covers its end at lambda0 by positivity of the alpha coefficient.
    ceiling = Q(1,2**256)
    corners = ((1-crossing, width+ceiling),
               (alpha_max, 1+95*lam0+ceiling))
    A = 1 - q + q*tilt
    B = (1-q)**2 + (1-(1-q)**2)*tilt
    assert A*A > B > A and alpha_max >= 1 and 0 <= record < kappa

    def log_bracket(value):
        t = value - 1
        assert 0 <= t <= Q(1, 1000)
        lower = t - t**2/2 + t**3/3 - t**4/4
        return lower, lower + t**5/5

    log_y = log_bracket(tilt)[0]
    log_A = log_bracket(A)[1]
    log_B = log_bracket(B)[1]
    rates = []
    for x, u in corners:
        assert x <= u <= 2*x
        rates.append((kappa-record)*log_y - (2*x-u)*log_A - (u-x)*log_B)
    assert count < Q(14012,10**13) < Q(14094,10**13) < min(rates)
    print(f"N0 = ceil(q * 2^512) = {N0}, finite coefficient {gamma}")
    print("log count / m < 1.4012e-9, both corner rates > 1.4094e-9")

    b = (S-1)/R
    poly = (575712,-3609715,2945000)
    assert (Q(poly[0],3040000), Q(poly[1],3040000), Q(poly[2],3040000)) == (
        Q(96,95)*b, -(1+b), kappa)
    lo, hi = Q("0.96409665161"), Q("0.96409665162")

    def value(p):
        return (poly[0]*p+poly[1])*p+poly[2]

    assert 2*poly[0]+poly[1] < 0 and value(lo) > 0 > value(hi)
    assert lam0 < b/95 < Q(1,100) and hi + 95*(1-lo)*lam0 < kappa
    assert Q("0.98662343")**2*hi < kappa**2 < Q("0.98662345")**2*lo
    print("limiting coefficient (31/32)/sqrt(q*) in (0.98662343, 0.98662345)")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=(32,100))
    args = parser.parse_args()
    check_host()
    for R in ([args.row] if args.row else [32,100]):
        check_cover_constants(R)
        tables = json.loads((HERE/f"allocations-{R}.json").read_text())
        grid = Grid(R)
        start = covered = blocks = 0
        margins = []
        for row in tables:
            assert row["lo"] == start
            nr, nb, margin = grid.check(row)
            covered += nr
            blocks += nb
            margins.append(margin)
            start = row["hi"]+1
        assert start == grid.node_count
        assert covered == grid.node_count * (grid.node_count + 1) // 2
        margin_floor = (ceil(min(margins) * 10**6) - 1) / 10**6
        print(f"R={R}, {covered} center/overlap cases, {blocks} certified blocks, "
              f"least margin over R > {margin_floor:.6f}",
              flush=True)


if __name__ == "__main__":
    main()
