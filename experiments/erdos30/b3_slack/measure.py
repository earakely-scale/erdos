"""Exact arithmetic for the covering identity and the endpoint capacity test."""
from fractions import Fraction
from math import comb, sqrt

import numpy as np


def prefix(values):
    return np.concatenate(([0], np.cumsum(values, dtype=np.int64)))


def square_sum(values):
    # Table sums of squares can exceed int64.
    return sum(int(value)**2 for value in values)


class TrackC:
    name = "C"
    levels = np.array([30, 121, 94, 102, 100, 100], dtype=np.int64)
    kernel = np.array([8, 29, 8], dtype=np.int64)
    correlations = np.correlate(kernel, kernel, mode="full")[2:]

    def __init__(self, n):
        a = Fraction(3 * 969, 45**2)
        b = 1 + 2 * (Fraction(square_sum(self.levels), 3 * 100**2) - 2)
        # A full smoothing window fits between the two nonconstant boundaries.
        self.block = max(1, min(n // 11, round(sqrt(a / b) * n**0.75 / 3)))
        self.h = 3*self.block
        self.p_den = 45*self.block
        self.q_den = 100
        self.energy = 969*self.block

    def table(self, n):
        table = np.full(n+self.h-1, self.q_den, dtype=np.int64)
        shoulder = np.repeat(self.levels[:4], self.block)
        table[:len(shoulder)] = shoulder
        table[-len(shoulder):] = shoulder[::-1]
        return table

    def cover(self, table):
        sums = prefix(table)
        n = len(table) - self.h + 1
        cover = np.zeros(n, dtype=np.int64)
        for i, weight in enumerate(self.kernel):
            left = i*self.block
            cover += weight*(sums[left+self.block:left+self.block+n] - sums[left:left+n])
        return cover

    def smooth(self, marks, n):
        changes = np.zeros(n+self.h, dtype=np.int64)
        for i, weight in enumerate(np.diff(self.kernel, prepend=0, append=0)):
            changes[marks + i*self.block] += weight
        return np.cumsum(changes)[:-1]

    def correlation(self, shift):
        block, offset = divmod(shift, self.block)
        levels = np.append(self.correlations, 0)
        return (self.block-offset)*levels[block] + offset*levels[block+1]


class Ramp:
    name = "ramp"

    def __init__(self, n):
        self.h = min(n, max(2, round(sqrt(2)*n**0.75)))
        self.p_den = self.h*(self.h+1)//2
        self.q_den = 10**8
        self.energy = self.h*(self.h+1)*(2*self.h+1)//6

    def table(self, n):
        # For 2(1-t) the renewal shoulder is on the right. Work in reflected
        # coordinates, so the smoothing coefficients are 1,...,H.
        h = self.h
        length = n + h - 1
        depth = min(length, 9*h)
        candidate = np.full(length, self.q_den, dtype=np.int64)
        # The first H values are (1+1/H)^(j+1)-1. Subsequent values are
        # rolling means. Generate the seed on a finer integer grid.
        fine_den = self.q_den**2
        ring = [0]*h
        value = 0
        for j in range(h):
            value += (value+fine_den+h//2)//h
            ring[j] = value
            candidate[j] = (value+self.q_den//2)//self.q_den
        rolling = sum(ring)
        for j in range(h, depth):
            value = (rolling+h//2)//h
            slot = j % h
            rolling += value-ring[slot]
            ring[slot] = value
            candidate[j] = (value+self.q_den//2)//self.q_den
        # Check every cover exactly and raise uniformly by the minimum
        # sufficient grid amount.
        deficit = self.p_den*self.q_den - int(self.cover(candidate).min())
        if deficit > 0:
            candidate += (deficit + self.p_den - 1)//self.p_den
        return candidate

    def cover(self, table):
        h = self.h
        sums = prefix(table)
        first = np.dot(table[:h], np.arange(1, h+1, dtype=np.int64))
        changes = h*table[h:] - (sums[h:-1] - sums[:-h-1])
        return np.concatenate(([first], first + np.cumsum(changes)))

    def smooth(self, marks, n):
        changes = np.zeros(n+self.h+1, dtype=np.int64)
        changes[marks] += 1
        changes[marks+self.h] -= self.h+1
        changes[marks+self.h+1] += self.h
        return np.cumsum(np.cumsum(changes))[:-2]

    def correlation(self, shift):
        remaining = self.h - shift
        linear = remaining*(remaining+1)//2
        squares = remaining*(remaining+1)*(2*remaining+1)//6
        return squares + shift*linear


def endpoint_capacity(marks, n, width):
    """Independently check both the uncolored and the parity capacities."""
    left = marks[marks < width]
    right = marks[marks >= n-width]
    assert 2*width <= n
    pairs = comb(len(left), 2) + comb(len(right), 2)
    same_parity = 0
    for side in (left, right):
        odd = int(np.count_nonzero(side % 2))
        same_parity += comb(odd, 2) + comb(len(side)-odd, 2)
    assert pairs <= width-1
    assert same_parity <= (width-1)//2
    assert pairs-same_parity <= width//2
    return len(left), len(right), pairs, same_parity


def projected_endpoint_counts(q, t, k, certificate, width):
    """Invert the projection of the ramp on the first width sites at each end."""
    h = certificate.h
    # Q has denominator q_den and its squared norm has numerator t.
    # Convert the projected values to the integer kernel's scale.
    factor = Fraction(k * certificate.p_den * certificate.q_den, t)
    # For the rising ramp, the first difference is the cumulative count.
    rising = int(q[width-1]) - (int(q[width-2]) if width > 1 else 0)
    # At the opposite end, the descending ramp gives
    # U_j = H M_j - sum_{i < j} M_i for cumulative counts M_j.
    previous_sum = Fraction(0)
    for value in q[-width:][::-1]:
        falling = (int(value) + previous_sum)/h
        previous_sum += falling
    return factor*falling, factor*rising


def wrap_test(certificate, marks, n, modulus, used, delta):
    """Count cross-end pairs whose complementary short differences are missing."""
    h = certificate.h
    width = max(1, h//16)
    result = dict(wrap_width=width, wrap_pairs="", wrap_overlap="", wrap_delta_scaled="")
    if modulus-n+2*width-1 >= h:
        return result
    left = marks[marks < width]
    right = marks[marks >= n-width]
    wrapped = (modulus - right[:, None] + left).ravel()
    assert len(np.unique(wrapped)) == len(wrapped)
    overlap = np.isin(wrapped, used)
    missing_weight = 2*int(certificate.correlation(wrapped[~overlap]).sum())
    assert delta >= missing_weight
    result.update(
        wrap_pairs=len(wrapped), wrap_overlap=int(overlap.sum()),
        wrap_delta_scaled=missing_weight/certificate.p_den**2*n**0.25,
    )
    return result


def measure(certificate, marks, n, differences, modulus=None):
    marks = np.asarray(marks, dtype=np.int64)
    ramp = isinstance(certificate, Ramp)
    oriented = n-1-marks[::-1] if ramp else marks
    h = certificate.h
    p_den = certificate.p_den
    q_den = certificate.q_den
    k = len(marks)
    q = certificate.table(n)
    covers = certificate.cover(q)
    assert len(covers) == n and np.all(covers >= p_den*q_den)
    u = certificate.smooth(oriented, n)
    assert len(u) == len(q) and np.all(u >= 0)
    assert int(u.sum()) == k*p_den

    t = square_sum(q)
    u2 = square_sum(u)
    c = sum(map(int, covers[oriented]))
    assert c == sum(int(a)*int(b) for a, b in zip(u, q))
    v = t*u2-c*c
    assert v >= 0
    used = differences[differences < h]
    corr = certificate.correlation(used)
    delta = p_den**2 - certificate.energy - 2*int(corr.sum())
    assert delta >= 0
    assert u2 + delta == p_den**2 + (k-1)*certificate.energy
    assert c*c + v + t*delta == t*(p_den**2 + (k-1)*certificate.energy)

    scale = n**0.75
    band = max(1, h//2)
    left = int(np.count_nonzero(marks < band))
    right = int(np.count_nonzero(marks >= n-band))
    mid_start = (n-band)//2
    middle = int(np.count_nonzero((marks >= mid_start) & (marks < mid_start+band)))
    parity = int(np.count_nonzero(marks % 2))
    width = max(1, h*h//(16*n))
    narrow_left, narrow_right, pairs, even_pairs = endpoint_capacity(marks, n, width)
    if ramp:
        assert width <= h
        projected_left, projected_right = projected_endpoint_counts(q, t, k, certificate, width)
        proxy_gap = (
            projected_left*(projected_left-1) + projected_right*(projected_right-1)
        )/2 - (width-1)
        proxy_rejected = int(min(projected_left, projected_right) >= 1 and proxy_gap > 0)
    result = dict(
        h=h, k=k, surplus=(k-sqrt(n))/n**0.25,
        a=h*certificate.energy/p_den**2, b=(t/q_den**2-(n-1))/h,
        cover_slack=float(Fraction(c, p_den*q_den)-k),
        V=v/(p_den*q_den)**2, delta=delta/p_den**2,
        V_scaled=v/((p_den*q_den)**2*scale), delta_scaled=delta/p_den**2*n**0.25,
        phi=v/(t*k*certificate.energy),
        used_close=np.searchsorted(used, band, side="right")/band,
        left_density=left*n/(band*k), middle_density=middle*n/(band*k),
        right_density=right*n/(band*k), odd_fraction=parity/k,
        width=width, narrow_left=narrow_left, narrow_right=narrow_right,
        narrow_pairs=pairs, narrow_even_pairs=even_pairs,
        projected_left=float(projected_left) if ramp else "",
        projected_right=float(projected_right) if ramp else "",
        proxy_gap=float(proxy_gap) if ramp else "",
        proxy_rejected=proxy_rejected if ramp else "",
    )
    result.update(wrap_test(certificate, marks, n, modulus or n, used, delta))
    if modulus is not None:
        assert result["wrap_overlap"] in ("", 0)
    return result
