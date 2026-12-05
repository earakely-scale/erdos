"""Replay row.json against the Lean specification `PlacementCert` (GridBridge.lean).

The potential is the direct convolution `conv` with the integer kernel `broadK` of
GridWitness.lean, not the second differences of verify.py, and the share numerators are
compared placement by placement with `share_num`. Every comparison below is one conjunct of
`PlacementCert l i` with the canonical choices of X, Q, Y, m and z.
"""

import json
import sys
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

V = SimpleNamespace(**run_path(str(Path(__file__).resolve().parent / "verify.py")))

D = 282240000
COEF = (705600, 88200, 137200, 110250, 35280, 181300, 36000)
assert D == V.KERNEL_DEN and list(COEF) == V.COEFS


def broad_k(n):
    return sum(c * max(0, 16*h - abs(n)) for h, c in enumerate(COEF, 1))


def grid_k(n):
    return broad_k(n) + (1128960000 if n == 0 else 0)


BROAD = [broad_k(n) for n in range(-512, 513)]
assert all(grid_k(t) == V.KERNEL[V.RANGE+t] for t in range(-V.RANGE, V.RANGE+1))
assert all(grid_k(t) == 0 for t in range(-512, 513) if abs(t) > V.RANGE)


def witness(record):
    level, bins = record
    b = [bins[j // 8] for j in range(513)]
    conv = [sum(BROAD[512+j-k] * b[k] for k in range(max(0, j-111), min(512, j+111)+1))
            for j in range(513)]
    assert all(BROAD[512+j-k] == 0 for j in (0, 300) for k in range(513) if abs(j-k) > 111)
    norm = sum(b[j] * conv[j] for j in range(513))
    q = -(-1024 * norm // D)
    x = [max(0, level - 16*c // D) for c in conv]
    assert 1024 * norm <= q * D                                     # hQ
    assert all(level * D <= 16*c + xj * D for c, xj in zip(conv, x))  # hX
    return level, q, x, sum(v*v for v in x)


def main():
    data = json.loads((V.HERE / "row.json").read_text(encoding="ascii"))
    entries = json.loads(V.TABLE.read_text(encoding="ascii"))
    wits = [witness(r) for r in data["witnesses"]]
    seen = set()
    terms = 0
    for entry, blocks in zip(entries, data["rows"]):
        row = V.AllocationRow(entry)
        for a, b, c, d, wid in blocks:
            level, q, x, xsq = wits[wid]
            low, high = max(-V.RANGE, -a), min(V.RANGE, 512-b)
            offsets = range(low, high+1)
            m = dict(row.coefficient_bounds(a, b, c, d, low, high))
            assert sorted(m) == list(offsets)
            y = {t: min(x[a+t:b+t+1]) for t in offsets}
            z = {t: 2*6997*grid_k(t)*m[t] // (1000*D) for t in offsets}
            assert all(z[t] * (1000*D) <= 2*6997*grid_k(t)*m[t] for t in offsets)   # hz
            lhs = 32002*(400*65536**2) + 100000*(q + xsq + sum(max(0, y[t]-z[t])**2
                                                              for t in offsets))
            rhs = 8*3099999*65536*level + 100000*sum(y[t]**2 for t in offsets)
            assert lhs < rhs                                                         # htest
            for i in range(a, b+1):
                for l in range(max(row.lo, i+c), min(row.hi, i+d)+1):
                    assert (i, l) not in seen and 0 <= i <= l <= 512
                    seen.add((i, l))
                    for t in offsets:
                        j = i + t
                        assert 0 <= j <= 512                                         # hmem
                        assert y[t] <= x[j]                                          # hY
                        assert m[t] <= row.share_num(l, i, j)                        # hm
                    terms += len(offsets)
    assert seen == {(i, l) for l in range(513) for i in range(l+1)}
    print(f"{len(wits)} witnesses; PlacementCert holds on all {len(seen)} pairs 0 <= i <= l <= 512")
    print(f"{terms} share numerators compared placement by placement")


if __name__ == "__main__":
    sys.exit(main())
