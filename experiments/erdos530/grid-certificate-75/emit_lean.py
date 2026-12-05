"""Mirror of gridCheck75 (ErdosSwarm/Erdos530Gap75/GridCheck.lean) and a Lean emitter.

Standard library only.

  python3 -IB emit_lean.py --tables           print the packed constants of GridCheck.lean
                                              (kerBTable, kerP) as hexadecimal numbers
  python3 -IB emit_lean.py --check            replay every block of row.json with the
                                              arithmetic of gridCheck75 (naive loops, natural
                                              numbers, truncated subtraction) and compare each
                                              block's numerator with verify.py's
  python3 -IB emit_lean.py --emit 3 [--blocks 0 40] [--name sample3]
                                              print a Lean theorem for the blocks of the
                                              allocation entry with this index (0-based)

An emitted term is `gridCheck75 r last PL PR [(Bn, L), …] [(a, b, c, d, w), …]`:
`r` is the radius of the entry (0 for a knot entry), `last` the last profile position (`hi`
for a knot entry, `r` for a radius entry), `PL` and `PR` the decoded integer profiles of the
12 signed bands in 16-bit digits at index `band * (last + 1) + position` (`PR = 0` for a knot
entry), `Bn` the 65 binned masses of a witness in 16-bit digits, `L` its level, and `w` the
index of the block's witness in the list of the witnesses that the emitted blocks use.
"""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))   # for python3 -I
import verify as V  # noqa: E402

HERE = Path(__file__).resolve().parent
D = V.KERNEL_DEN                      # 282240000
A = V.COEFS                           # a_h = c_h D / (1600 h^2)
TOP = 4294967295


def kerB(d):
    """D times the seven broad tents of W at grid distance d >= 0."""
    return sum(a * max(0, 16*h - d) for h, a in enumerate(A, 1))


KERB_TABLE = [kerB(d) for d in range(112)]
KER_P = sum(kerB(abs(t)) << (64 * (t + 111)) for t in range(-111, 112))


def pack(bits, values):
    return sum(v << (bits * k) for k, v in enumerate(values))


def digit(bits, x, j):
    return (x >> (bits * j)) & ((1 << bits) - 1)


def sub(x, y):
    return max(0, x - y)


def clip(last, x):
    return sub(x, sub(x, last))


def min_r(f, n):
    a = TOP
    for k in range(n):
        a = sub(a, sub(a, f(k)))
    return a


def max_r(f, n):
    a = 0
    for k in range(n):
        a = a + sub(f(k), a)
    return a


def band75(lo, s):
    d = sub(s, lo) + sub(lo, s)
    k = sum(sub(1, sub(x, d)) for x in (12, 24, 40, 56, 80))
    return 2*k + sub(1, sub(1, sub(s, lo)))


def ker75(d):
    return digit(32, pack(32, KERB_TABLE), d) + 4*D*sub(1, d)


def prepare75(Bn, L):
    """(X as a list, need) as in prepared75, or None if the level test fails."""
    if not 0 < L < 131072:
        return None
    MP = pack(64, [digit(16, Bn, j // 8) for j in range(513)])
    BR = MP * KER_P
    x = [sub(L, 16*digit(64, BR, j + 111) // D) for j in range(513)]
    norm = sum(digit(64, MP, j) * digit(64, BR, j + 111) for j in range(513))
    pen = (1024*norm + (D-1)) // D + sum(v*v for v in x)
    need = sub(16001 * 1717986918400000 + 50000000*pen + 1, 812646137856000*L)
    return x, need


def own75(r, last, pl, pr, a, b, c, d, band):
    def left(q):
        return pl[band][clip(last, a + q)]
    if r == 0:
        return min_r(left, b - a + 1)
    m1 = min_r(left, b - a + 1) if a < r else TOP
    m2 = min_r(lambda q: pr[band][clip(last, c + q)], d - c + 1) if c < r else TOP
    m3 = pl[band][last] if (r <= b and r <= d) else TOP
    return min(m1, m2, m3)


def partner75(r, last, pl, pr, lo, a, b, c, d, band, s):
    lm = max_r(lambda q: pl[band][clip(last, sub(c + lo + q, s))], d - c + 1)
    if r == 0:
        return lm
    rm = max_r(lambda q: pr[band][clip(last, sub(a + s + q, lo))], b - a + 1)
    if r + s <= c + lo:
        p = rm
    elif a + s < r + lo:
        p = max(lm, rm)
    else:
        p = lm
    if r + s <= d + lo and r + lo <= b + s:
        p = max(p, pl[band][last])
    return p


def block75(r, last, pl, pr, prep, block):
    """(verdict, 500·numerator-side slack) of one block under gridCheck75's arithmetic."""
    a, b, c, d, w = block
    if not (a <= b <= 512 and c <= d <= 512 and w < len(prep)):
        return False, None
    x, need = prep[w]
    lo = sub(a, sub(a, 111))
    n = lo + sub(512 - b, sub(512 - b, 111)) + 1
    y = [min_r(lambda q: x[a - lo + s + q], b - a + 1) for s in range(n)]
    own = [own75(r, last, pl, pr, a, b, c, d, band) for band in range(12)]
    saved = 0
    for s in range(n):
        if d + lo < s:
            coef = 32768
        else:
            band = band75(lo, s)
            coef = sub(16384 + own[band], partner75(r, last, pl, pr, lo, a, b, c, d, band, s))
        z = 13994 * ker75(sub(s, lo) + sub(lo, s)) * coef // 282240000000
        res = sub(y[s], z)
        saved += sub(y[s]*y[s], res*res)
    return need <= 50000000*saved, 50000000*saved - need


def profiles(entry):
    """(r, last, left profiles, right profiles) as lists of 12 lists of integers."""
    row = V.AllocationRow(entry)
    left = [p.values for p in row.left]
    if row.radius is None:
        return 0, row.hi, left, [[0]*(row.hi+1) for _ in left]
    return row.radius, row.radius, left, [p.values for p in row.right]


def check():
    data = json.loads((HERE / "row.json").read_text(encoding="ascii"))
    entries = json.loads(V.TABLE.read_text(encoding="ascii"))
    assert pack(32, KERB_TABLE) >> (32*112) == 0 and KERB_TABLE[111] > 0 and kerB(112) == 0
    assert 16001 * 1717986918400000 == 27489508681318400000 == 16001 * V.BOUND_DEN
    assert 812646137856000 == 500 * 8 * V.MASS_NUM * V.POT_UNIT and 50000000 == 500 * V.MASS_DEN
    assert all(V.kernel_num(t) == ker75(abs(t)) for t in range(-111, 112))
    assert all(V.band_index(t) == band75(111, t + 111) for t in range(-111, 112))
    wit = [(pack(16, bins), level) for level, bins in data["witnesses"]]
    prep = [prepare75(*w) for w in wit]
    ref = [V.prepare(rec) for rec in data["witnesses"]]
    for (x, need), (base, xv) in zip(prep, ref):
        assert x == xv
        # verify.py: 500·(base + 10^5·saved) > 16001·BOUND_DEN
        assert need == max(0, 16001*V.BOUND_DEN + 1 - 500*base)
    blocks = worst = 0
    least = None
    for rid, (entry, rows) in enumerate(zip(entries, data["rows"])):
        r, last, pl, pr = profiles(entry)
        row = V.AllocationRow(entry)
        for bid, block in enumerate(rows):
            a, b, c, d, w = block
            ok, slack = block75(r, last, pl, pr, prep, block)
            base, xv = ref[w]
            low, high = max(-V.RANGE, -a), min(V.RANGE, V.N - b)
            saved = 0
            for t, coeff in row.coefficient_bounds(a, b, c, d, low, high):
                z = 2*6997*V.KERNEL[V.RANGE+t]*coeff // (1000*V.KERNEL_DEN)
                yv = min(xv[a+t:b+t+1])
                res = max(0, yv - z)
                saved += yv*yv - res*res
            num = base + V.MASS_DEN*saved
            assert ok and slack == 500*num - 16001*V.BOUND_DEN - 1, (rid, bid)
            blocks += 1
            if least is None or num < least[0]:
                least = num, rid, bid
    print(f"{len(prep)} witnesses and {blocks} blocks pass under gridCheck75's arithmetic;")
    print("every numerator equals verify.py's;")
    print(f"least numerator {least[0]} / {V.BOUND_DEN} = {least[0] / V.BOUND_DEN:.10f} "
          f"at entry {least[1]}, block {least[2]}")


def emit(index, first, stop, name):
    data = json.loads((HERE / "row.json").read_text(encoding="ascii"))
    entries = json.loads(V.TABLE.read_text(encoding="ascii"))
    r, last, pl, pr = profiles(entries[index])
    blocks = data["rows"][index][first:stop]
    used = sorted({blk[4] for blk in blocks})
    local = {w: k for k, w in enumerate(used)}
    stride = last + 1
    PL = pack(16, [v for row in pl for v in row[:stride]])
    PR = pack(16, [v for row in pr for v in row[:stride]]) if r else 0
    assert all(len(row) == stride for row in pl)
    ws = ", ".join(f"(0x{pack(16, data['witnesses'][w][1]):x}, {data['witnesses'][w][0]})"
                   for w in used)
    bs = ", ".join(f"({a}, {b}, {c}, {d}, {local[w]})" for a, b, c, d, w in blocks)
    print(f"theorem {name} : gridCheck75 {r} {last}\n    0x{PL:x}\n    0x{PR:x}\n"
          f"    [{ws}]\n    [{bs}] = true := by\n  decide +kernel")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tables", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--emit", type=int)
    parser.add_argument("--blocks", type=int, nargs=2)
    parser.add_argument("--name")
    args = parser.parse_args()
    if args.tables:
        print(f"kerBTable : 0x{pack(32, KERB_TABLE):x}")
        print(f"kerP : 0x{KER_P:x}")
    if args.check:
        check()
    if args.emit is not None:
        first, stop = args.blocks if args.blocks else (0, None)
        emit(args.emit, first, stop, args.name or f"sample{args.emit}")


if __name__ == "__main__":
    main()
