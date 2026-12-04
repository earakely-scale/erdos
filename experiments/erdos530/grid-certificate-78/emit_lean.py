"""Mirror of gridCheck78 (ErdosSwarm/Erdos530Gap78/GridCheck.lean) and a Lean emitter.

Standard library only.

  python3 -IB emit_lean.py --check            replay every entry of row.json with the
                                              arithmetic of gridCheck78 and compare each
                                              block's verdict and margin with verify.py's
                                              formulas (computed here independently of it)
  python3 -IB emit_lean.py --emit 17 30 112   print Lean theorems `group<k>` for the entries
                                              with these indices (0-based) in row.json

The emitted terms are `gridCheck78 first last [(H, L), …] [(end, w), …] [(end, w), …]` with
the 111 heights packed into the hexadecimal number `H` (16 bits each, lowest index first).
"""

import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEIGHTS = (1000, 650, 463, 330, 228, 146, 77, 16, 0)


def heights78(q):
    return HEIGHTS[q] if q < 9 else 0


def node78(m):
    return heights78(m // 12) * (12 - m % 12) + heights78(m // 12 + 1) * (m % 12)


def env78(r):
    return node78(max(0, r - 2))


def ker78(d):
    return 7 * max(0, 120 - d) + 43200 * max(0, 1 - d)


def coef78(lo, f, l, h, right, s):
    if right:
        return 24000 if h + s < lo else 12000 + f - env78(max(0, l + s - lo))
    return 24000 if h + lo < s else 12000 + f - env78(max(0, l + lo - s))


def z78(lo, f, l, h, right, s):
    return 6144000 * (7999 * 16777216 * ker78(abs(s - lo)) * coef78(lo, f, l, h, right, s)
                      // 144000000000) // 16777216


def pack(heights):
    return sum(h << (16 * v) for v, h in enumerate(heights))


def digit(bits, x, j):
    return (x >> (bits * j)) & ((1 << bits) - 1)


def prepared(first, last, lo, n, H, L):
    """(Y list, budget) as in prepared78, or None if the level test fails."""
    if not 0 < L < 12288000:
        return None
    knots = [sum(digit(16, H, q + v) for v in range(15)) for q in range(98)]
    x = [max(0, L - 7 * ((8 - j % 8) * knots[j // 8] + j % 8 * knots[j // 8 + 1]))
         for j in range(769)]
    y = [min([4294967295] + [x[first - lo + s + q] for q in range(last - first + 1)])
         for s in range(n)]
    bud = (400 * 3099999 * 43200 * 1024 * L + 20000000 * sum(v * v for v in y)
           - (6403 * (100000 * 6000 * 43200 * 1024**2)
              + 20000000 * (7 * 43200 * (8 * sum(digit(16, H, v)**2 for v in range(111)))
                            + sum(v * v for v in x))))
    return y, max(0, bud)


def grid_check78(first, last, ws, left, right):
    """The verdict of gridCheck78 and the list of block margins budget − 20000000·residual."""
    margins = []
    if not first <= last <= 384:
        return False, margins
    lo = min(119, first)
    n = lo + min(119, 768 - last) + 1
    f = node78(last + 1)
    prep = []
    for H, L in ws:
        p = prepared(first, last, lo, n, H, L)
        if p is None:
            return False, margins
        prep.append(p)
    ok = True
    for orientation, blocks in ((False, left), (True, right)):
        start = 0
        for end, index in blocks:
            if type(end) is not int or type(index) is not int or end < 0 or index < 0:
                # gridCheck78 takes natural numbers; without this a negative index would
                # pick a witness from the end of the Python list.
                raise ValueError(f"block ({end!r}, {index!r}) is not a pair of natural numbers")
            if not start <= end <= 217:
                return False, margins
            y, bud = prep[index] if index < len(prep) else ([0] * n, 0)
            res = sum(max(0, y[s] - z78(lo, f, start, end, orientation, s))**2 for s in range(n))
            margins.append(bud - 20000000 * res)
            ok = ok and 20000000 * res < bud
            start = end + 1
        ok = ok and start == 218
    return ok, margins


def lean_term(group):
    first, last = group["centers"]
    ws = ", ".join(f"(0x{pack(w['boxes']):x}, {w['level']})" for w in group["witnesses"])
    left = ", ".join(f"({e}, {i})" for e, i in group["left"])
    right = ", ".join(f"({e}, {i})" for e, i in group["right"])
    return f"gridCheck78 {first} {last}\n    [{ws}]\n    [{left}]\n    [{right}]"


def reference_margins(group):
    """Block numerators of verify.py, recomputed from its formulas with lists (no packing):
    200·numerator − 6403·BOUND_DEN for each block, left blocks first."""
    def profile(distance):
        if distance >= 96:
            return 0
        k, r = divmod(distance, 12)
        return (12 - r) * HEIGHTS[k] + r * HEIGHTS[k + 1]

    first, last = group["centers"]
    offsets = range(max(-119, -first), min(119, 768 - last) + 1)
    f = min(profile(min(j, 768 - j)) for j in range(max(0, first - 1), last + 2))
    bound_den = 10**5 * 6000 * 43200 * 1024**2
    out = []
    for name, direction in (("left", -1), ("right", 1)):
        start = 0
        for end, index in group[name]:
            w = group["witnesses"][index]
            hs, level = w["boxes"], w["level"]
            x = [max(0, level - 7 * sum(hs[k // 8] for k in range(j, j + 120)))
                 for j in range(769)]
            local = [min(x[first + t:last + t + 1]) for t in offsets]
            residual = sum(v * v for v in x) - sum(v * v for v in local)
            for t, y in zip(offsets, local):
                st = direction * t
                kernel = 7 * max(0, 120 - abs(t)) + (43200 if t == 0 else 0)
                if end + st < 0:
                    c = 24000
                else:
                    c = 12000 + f - profile(max(0, min(98, max(0, start + st)) - 2))
                score = 7999 * 2**24 * kernel * c // (1000 * 6000 * 2 * 12000)
                z = 6000 * 1024 * score // 2**24
                residual += max(0, y - z)**2
            numerator = (2 * (31 * 10**5 - 1) * 43200 * 1024 * level
                         - 10**5 * (7 * 43200 * 8 * sum(h * h for h in hs) + residual))
            out.append(200 * numerator - 6403 * bound_den)
            start = end + 1
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE / "row.json")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--emit", type=int, nargs="*")
    args = parser.parse_args()
    groups = json.loads(args.certificate.read_text(encoding="ascii"))
    if args.check:
        blocks = 0
        least = None
        for group in groups:
            first, last = group["centers"]
            ws = [(pack(w["boxes"]), w["level"]) for w in group["witnesses"]]
            ok, margins = grid_check78(first, last, ws, group["left"], group["right"])
            if not ok:
                raise SystemExit(f"gridCheck78 mirror fails at centres {first}..{last}")
            if margins != reference_margins(group):
                raise SystemExit(f"margins differ from verify.py's formulas at {first}..{last}")
            blocks += len(margins)
            least = min(margins) if least is None else min(least, min(margins))
        print(f"{len(groups)} entries, {blocks} blocks: the mirror of gridCheck78 passes and "
              f"every margin equals 200*numerator - 6403*BOUND_DEN of verify.py")
        print(f"least margin {least} (in units of 1/(200*BOUND_DEN))")
    for k in args.emit or []:
        print(f"theorem group{k} : {lean_term(groups[k])} = true := by\n  decide +kernel\n")


if __name__ == "__main__":
    main()
