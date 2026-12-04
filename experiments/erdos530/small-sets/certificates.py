"""Integer witnesses, upper bounds, and exhaustive certificates for finite hosts."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def bits(values):
    return sum(1 << v for v in values)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def check_witness(host, witness):
    assert len(set(witness)) == len(witness) and set(witness) <= set(host)
    sums = {a + b for a, b in combinations_with_replacement(witness, 2)}
    assert len(sums) == comb(len(witness) + 1, 2)


def compile_tools(directory):
    sources = {
        "cyclic": ("cc", "-std=c11", HERE.parent / "dense/maxsidon.c"),
        "integer": ("cc", "-std=c11", HERE.parent / "other_side/sidon_max.c"),
        "rulers": ("c++", "-std=c++17", HERE / "rulers.cpp"),
    }
    binaries = {}
    for name, (compiler, standard, source) in sources.items():
        binary = Path(directory) / name
        subprocess.run([compiler, standard, "-O3", source, "-o", binary], check=True)
        binaries[name] = binary
    return binaries


def exact(host, method, binaries):
    if method == "cyclic":
        # Normalization and m > 2*span preserve every equality between pair sums.
        start = host[0]
        modulus = 2 * (host[-1] - start) + 1
        assert modulus <= 2048
        data = [modulus, len(host), *(x - start for x in host)]
    else:
        assert method == "integer" and len(host) <= 256
        data = [len(host), *host]
    output = subprocess.run([binaries[method]], input=" ".join(map(str, data)) + "\n",
                            text=True, capture_output=True, check=True)
    values = list(map(int, output.stdout.split()))
    if method == "cyclic":
        m, n, size, nodes, *marks = values
        assert (m, n) == (modulus, len(host))
        marks = [x + start for x in marks]
    else:
        size, nodes, *marks = values
    assert len(marks) == size
    check_witness(host, marks)
    return marks, size, {"method": method, "nodes": nodes}


@lru_cache(maxsize=None)
def catalogue(binary, k, diameter):
    output = subprocess.check_output([binary, str(k), str(diameter)], text=True)
    return [list(map(int, row.split())) for row in output.splitlines()]


def placements(shapes, diameter):
    return [bits(x + t for x in shape)
            for shape in shapes for t in range(diameter - shape[-1] + 1)]


def cannot_extend(host, pattern):
    marks = list(members(pattern))
    sums = {a + b for a, b in combinations_with_replacement(marks, 2)}
    return all(2*x in sums or any(x + y in sums for y in marks)
               for x in set(host).difference(marks))


def box_points(widths, strides):
    return [sum(x * stride for x, stride in zip(point, strides))
            for point in product(*(range(w) for w in widths))]


def differences(host):
    return sorted({b - a for a, b in combinations(host, 2)})


def neighbor_test(host, k, step, delta_sums):
    # Sum of the smallest q possible distinct differences versus the endpoint sum.
    q = step * k - step * (step + 1) // 2
    if q >= len(delta_sums):
        return True
    upper = 0
    for i in range(step):
        min_width = comb(i + 1, 2)
        left = max(host[i], host[0] + min_width)
        right = min(host[-1 - i], host[-1] - min_width)
        upper += (step - i) * (right - left)
    return delta_sums[q] > upper


def window_test(k, shifts, support_size):
    q, r = divmod(k * len(shifts), support_size)
    return support_size * q * (q - 1) // 2 + r * q > comb(len(shifts), 2)


def sumset_size(host_mask, shifts):
    union = 0
    for t in shifts:
        union |= host_mask << t
    return union.bit_count()


def window_candidates(host, axes):
    span = host[-1] - host[0]
    for length in range(2, min(128, span + 1) + 1):
        yield range(length)
    if axes:
        dims, strides = axes
        for widths in product(*(range(2, d + 1) for d in dims)):
            if prod(widths) <= 160:
                yield box_points(widths, strides)


def delta_prefix(host):
    prefix = [0]
    for d in differences(host):
        prefix.append(prefix[-1] + d)
    return prefix


def upper_bound(host, lower, axes=None):
    prefix = delta_prefix(host)
    host_mask = bits(host)
    windows = [(shifts, sumset_size(host_mask, shifts))
               for shifts in window_candidates(host, axes)]
    for k in range(lower + 1, len(host) + 1):
        if comb(k, 2) >= len(prefix):
            return k - 1, {"method": "differences"}
        for step in range(1, k):
            if neighbor_test(host, k, step, prefix):
                return k - 1, {"method": "neighbors", "step": step}
        for shifts, support in windows:
            if window_test(k, shifts, support):
                return k - 1, {"method": "translates", "shifts": list(shifts)}
    return len(host), {"method": "cardinality"}


def verify_upper(row, binaries):
    host, upper, cert = row["host"], row["upper"], row["proof"]
    k = upper + 1
    method = cert["method"]
    if method in ("cyclic", "integer"):
        _, size, proof = exact(host, method, binaries)
        assert (size, proof) == (upper, cert) and len(row["witness"]) == size
    elif method == "catalogue":
        marks, diameter = cert["marks"], cert["diameter"]
        assert 0 <= host[0] <= host[-1] <= diameter
        shapes = catalogue(binaries["rulers"], marks, diameter)
        assert shapes == cert["shapes"]
        host_mask = bits(host)
        fits = [p for p in placements(shapes, diameter) if p & host_mask == p]
        assert len(fits) == cert["survivors"]
        if k == marks:
            assert not fits
        else:
            assert k == marks + 1 and fits
            assert all(cannot_extend(host, p) for p in fits)
    elif method == "differences":
        assert comb(k, 2) > len(differences(host))
    elif method == "neighbors":
        step = cert["step"]
        assert 1 <= step < k <= len(host)
        # Replay the telescoping sums one separation at a time.
        delta = differences(host)
        count = sum(k - t for t in range(1, step + 1))
        endpoints = 0
        for t in range(1, step + 1):
            for i in range(t):
                span = i * (i + 1) // 2
                endpoints += min(host[-1-i], host[-1] - span) - max(host[i], host[0] + span)
        assert len(delta) < count or sum(delta[:count]) > endpoints
    elif method == "translates":
        shifts = cert["shifts"]
        assert shifts and len(set(shifts)) == len(shifts)
        support = len({a + t for a in host for t in shifts})
        assert window_test(k, shifts, support)
    else:
        assert method == "cardinality" and upper == len(host)
