"""Verify the four alternatives on the 60 marks of the accepted three-interval example."""

from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, gcd, isqrt
from pathlib import Path

import numpy as np


def load_module(name, relative_path):
    path = Path(__file__).resolve().parents[1] / relative_path
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def window_candidates(v, sites, max_length):
    """All multipliers up to sign for which a cyclic window can omit one site."""
    # A cyclic run of k-1 sites has complement gap equal to two adjacent gaps.
    # Test a subset first. A successful window must pass both tests.
    for low in range(1, v // 2 + 1, 4096):
        e = np.arange(low, min(v // 2 + 1, low + 4096), dtype=np.int64)
        for points in (sites[::4], sites):
            if not len(e):
                break
            images = (e[:, None] * points) % v
            images.sort(axis=1)
            gaps = np.empty_like(images)
            gaps[:, :-1] = images[:, 1:] - images[:, :-1]
            gaps[:, -1] = v + images[:, 0] - images[:, -1]
            largest = (gaps[:, :-1] + gaps[:, 1:]).max(axis=1)
            largest = np.maximum(largest, gaps[:, -1] + gaps[:, 0])
            e = e[largest >= v - max_length + 1]
        yield from map(int, e)


def check_four_classes():
    prev = load_module("accepted_structured_host", "upper-structured-host/check.py")
    search = load_module("accepted_projection_search", "upper-structured-stability2/search_alt3.py")
    # This accepted certificate checks classes 1 and 2 for the same coordinates.
    prev.check_finite_interval_witness()
    period, marks = prev.host.ruzsa(61)
    assert period == 3660 and {pow(2, j, 61) for j in range(60)} == set(range(1, 61))
    assert set(marks) == {i + 60*((i - pow(2, i, 61)) % 61) for i in range(60)}
    labels = sorted((x - 778) % period for x in marks)
    assert len(labels) == 60 and max(labels) < 3600
    sites = tuple(3840 * (x // 1200) + x % 1200 for x in labels)
    host_size = 12800
    k = len(sites)
    assert (k-1)**2 < Q(9, 32)*host_size <= k**2 and (min(sites), max(sites)) == (0, 8628)

    # Two adjacent residue classes are necessary for a digit section. Distinct
    # positive differences of its labels give L >= 1 + binom(required, 2).
    required = k - isqrt(host_size) // 20
    largest = [max(sum((x-r) % q < 2 for x in sites) for r in range(q))
               for q in range(3, (host_size-2) // comb(required, 2) + 1)]
    assert required == 55 and largest == [40, 30, 24, 20, 20, 18]
    print("Digit test: need", required, "sites, maxima for q = 3,...,8:", largest)

    edits, max_length = search.parameters(host_size, k)
    assert (edits, max_length) == (1, 3672)
    required = k - edits
    min_length = 1 + comb(required, 2)
    for g in range(2, 2*host_size // min_length + 1):
        assert max(sum(x % g == r for x in sites) for r in range(g)) < required

    array = np.array(sites, dtype=np.int64)
    passing = units = successful = 0
    for v in range(host_size // 2, 2*host_size + 1):
        for e in window_candidates(v, array, max_length):
            passing += 1
            if gcd(e, v) != 1:
                continue
            units += 1
            for run in search.windows(v, e, sites, edits, max_length):
                remaining_edits = edits - (k - len(run))
                if search.sidon_after_removals(run, remaining_edits):
                    successful += 1
    assert passing == 3032 and successful == 0
    print("Projected progression test:", passing, "window candidates,", units,
          "units,", successful, "Sidon index windows")


if __name__ == "__main__":
    check_four_classes()
