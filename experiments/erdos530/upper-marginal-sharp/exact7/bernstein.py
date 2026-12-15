"""Exact dyadic Bernstein certificates on the entire retention box, for n <= 7."""
from collections import Counter
from fractions import Fraction
from time import monotonic

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def corner_point(path, corner):
    starts = [0] * len(corner)
    levels = [0] * len(corner)
    for axis, upper in path:
        starts[axis] = 2 * starts[axis] + upper
        levels[axis] += 1
    return [Fraction(i + int(high), 1 << d) for i, high, d in zip(starts, corner, levels)]


def certify_box(root, denominator, initial_bound):
    """Return the split count and depth, or an exact negative box corner."""
    stack = [(root, ())]
    split_count = deepest = 0
    n = root.ndim
    corners = (slice(None, None, 2),) * n
    while stack:
        coeff, path = stack.pop()
        divisor = denominator * 4**len(path)
        if Fraction(int(coeff.min()), divisor) >= 0:
            continue
        c = coeff[corners]
        if c.min() < 0:
            idx = np.unravel_index(c.argmin(), c.shape)
            value = Fraction(int(c[idx]), divisor)
            return split_count, deepest, (corner_point(path, idx), value)
        if len(path) == 40:
            raise ArithmeticError(f"unresolved sub-box at depth 40, path={path}")

        # Bisect a middle index of a most-negative coefficient. Prefer the
        # coordinate along which its neighbouring coefficients rise the most.
        idx = np.unravel_index(coeff.argmin(), coeff.shape)
        def neighbours(axis):
            stem, tail = idx[:axis], idx[axis+1:]
            return int(coeff[stem + (0,) + tail]) + int(coeff[stem + (2,) + tail])
        axis = max((i for i, k in enumerate(idx) if k == 1), key=neighbours)
        # A split multiplies our common denominator by four. Promote before
        # *any* sum could overflow; Python integers then handle all later cuts.
        if coeff.dtype != object and initial_bound * 4**(len(path) + 1) >= 1 << 63:
            coeff = coeff.astype(object)
        a, b, c = coeff.swapaxes(0, axis)
        mid = a + 2 * b + c
        left = np.stack((4*a, 2*(a+b), mid)).swapaxes(0, axis)
        right = np.stack((mid, 2*(b+c), 4*c)).swapaxes(0, axis)
        stack.extend(((right, path + ((axis, 1),)), (left, path + ((axis, 0),))))
        split_count += 1
        deepest = max(deepest, len(path) + 1)
    return split_count, deepest, None


def certify_rules(n, weights, bound, rules, xs, xps, eids, nones, crosscheck, check_corner):
    """Use integer numerators with one common positive denominator at each depth."""
    start = monotonic()
    weights = list(map(int, weights))
    num, den = bound.as_integer_ratio()
    size = 1 << n
    initial_bound = (abs(num) + den * sum(weights)) * size
    assert 1 <= n <= 7 and min(weights) > 0
    dtype = np.int64 if initial_bound < (1 << 62) else object
    subset_weight = [0]
    for w in weights:
        subset_weight += [v + w for v in subset_weight]
    subset_weight = np.array(subset_weight, dtype=dtype)
    # The accepted split list is grouped by ternary multi-index.
    count = 1 << nones
    starts = np.cumsum(count) - count
    assert np.array_equal(eids, np.repeat(np.arange(3**n), count))
    active = xs | xps
    scale = 1 << (n - nones)
    forced = np.arange(size)[:, None] | (1 << np.arange(n))
    bits = 1 << np.arange(n)
    hist = Counter()
    depth = 0
    sample = {0, len(rules) // 2, len(rules) - 1}
    for i, rule in enumerate(rules):
        arr = np.array(rule, dtype=np.int64)
        # pv(Y) contains v exactly when the rule chooses v from Y union {v}.
        pv = np.bitwise_or.reduce(arr[forced] & bits, axis=1)
        contributions = subset_weight[active & pv[xs] & pv[xps]]
        sums = np.add.reduceat(contributions, starts)
        coeff = (num * size - den * sums * scale).reshape((3,) * n)
        if i in sample:
            crosscheck(rule, coeff, den * size)
        if Fraction(int(coeff.min()), den * size) >= 0:
            hist[0] += 1
            continue
        splits, d, fail = certify_box(coeff, den * size, initial_bound)
        hist[splits] += 1
        depth = max(depth, d)
        if fail is not None:
            pi, slack = fail
            check_corner(rule, pi, slack)
            print(f"corner violation: rule={i} pi={[str(v) for v in pi]} value={bound-slack} bound={bound}")
            print(f"rule masks={list(rule)}")
            return False
    print(f"classes={len(rules)} bisections={sum(k*m for k,m in hist.items())} "
          f"max_depth={depth} bisections_per_class={dict(sorted(hist.items()))} "
          f"seconds={monotonic() - start:.2f}")
    return True
