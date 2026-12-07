"""Exact consequences of bivariate polynomial equations over the rationals."""

from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class Poly:
    # Nonzero terms in decreasing lexicographic order, with x before y.
    terms: tuple[tuple[tuple[int, int], int], ...]

    @classmethod
    def from_dict(cls, coeffs):
        return cls(tuple(sorted(((m, c) for m, c in coeffs.items() if c), reverse=True)))

    def shifted(self, factor, shift=(0, 0)):
        a, b = shift
        return {(i + a, j + b): factor * c for (i, j), c in self.terms}

    def __add__(self, other):
        if isinstance(other, int):
            other = constant(other)
        return combine(self, 1, other, 1)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, int):
            other = constant(other)
        return combine(self, 1, other, -1)

    def __rsub__(self, other):
        return constant(other) - self

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly.from_dict(self.shifted(other))
        coeffs = {}
        for (i, j), c in self.terms:
            for (k, l), d in other.terms:
                m = (i + k, j + l)
                coeffs[m] = coeffs.get(m, 0) + c * d
        return Poly.from_dict(coeffs)

    __rmul__ = __mul__

    def primitive(self):
        if not self.terms:
            return self
        divisor = gcd(*(c for _, c in self.terms))
        if self.terms[0][1] < 0:
            divisor = -divisor
        if divisor == 1:
            return self
        return Poly(tuple((m, c // divisor) for m, c in self.terms))


def constant(n):
    return Poly((((0, 0), n),)) if n else Poly(())


ZERO = constant(0)
ONE = constant(1)
X = Poly((((1, 0), 1),))
Y = Poly((((0, 1), 1),))


def combine(left, a, right, b, left_shift=(0, 0), right_shift=(0, 0)):
    coeffs = left.shifted(a, left_shift)
    for m, c in right.shifted(b, right_shift).items():
        coeffs[m] = coeffs.get(m, 0) + c
    return Poly.from_dict(coeffs)


def quotient_if_divides(p, divisor):
    """Long division by a monic polynomial. None means a nonzero remainder."""
    (i, j), lc = divisor.terms[0]
    if lc != 1 or (i, j) == (0, 0):
        raise ValueError("expected a monic nonconstant divisor")
    quot = {}
    while p.terms:
        (a, b), c = p.terms[0]
        if a < i or b < j:
            return None
        shift = (a - i, b - j)
        quot[shift] = c
        p = combine(p, 1, divisor, -c, right_shift=shift)
    return Poly.from_dict(quot)


class Deduction:
    """Each stored polynomial vanishes at every admissible common zero of the inputs."""

    def __init__(self, sources, nonzero):
        self.sources = sources
        self.nonzero = nonzero
        self.indices = {}
        self.steps = []
        for i, p in enumerate(sources):
            self.indices.setdefault(p, i)

    def record(self, result, step):
        result = result.primitive()
        if result not in self.indices:
            self.indices[result] = len(self.sources) + len(self.steps)
            self.steps.append(step)
        return result

    def linear(self, f, a, g, b, sf=(0, 0), sg=(0, 0)):
        return self.record(combine(f, a, g, b, sf, sg),
                           ["add", self.indices[f], a, *sf, self.indices[g], b, *sg])

    def strip(self, f):
        if not f.terms:
            return f
        for k, factor in enumerate(self.nonzero):
            while (quot := quotient_if_divides(f, factor)) is not None:
                f = self.record(quot, ["div", self.indices[f], k])
        return f

    def reduce_once(self, f, basis):
        for (a, b), c in f.terms:
            for g in basis:
                (i, j), d = g.terms[0]
                if i <= a and j <= b:
                    h = gcd(c, d)
                    return self.linear(f, d // h, g, -c // h, sg=(a - i, b - j))
        return None

    def reduce(self, f, basis):
        while True:
            f = self.strip(f)
            reduced = self.reduce_once(f, basis)
            if reduced is None:
                return f
            f = reduced

    def derive(self):
        """Seek a constant contradiction with integer polynomial reductions and S-pairs."""
        pending = list(reversed(self.sources))
        known = []
        while pending:
            if ONE in self.indices:
                break
            r = self.reduce(pending.pop(), known)
            if not r.terms or r == ONE:
                continue
            (a, b), c = r.terms[0]
            for g in known:
                (i, j), d = g.terms[0]
                if min(i, a) or min(j, b):
                    m, n = max(a, i), max(b, j)
                    h = gcd(c, d)
                    pending.append(self.linear(r, d // h, g, -c // h,
                                               (m - a, n - b), (m - i, n - j)))
            known.append(r)
        if ONE in self.indices:
            return self.certificate()
        return None

    def certificate(self):
        """Keep just the instructions needed to derive 1, with local input indices."""
        start = len(self.sources)
        emitted = []
        indices = {}

        def emit(i):
            if i < start:
                return i
            if i not in indices:
                step = self.steps[i - start].copy()
                step[1] = emit(step[1])
                if step[0] == "add":
                    step[5] = emit(step[5])
                indices[i] = start + len(emitted)
                emitted.append(step)
            return indices[i]

        conclusion = emit(self.indices[ONE])
        return {"steps": emitted, "one": conclusion}
