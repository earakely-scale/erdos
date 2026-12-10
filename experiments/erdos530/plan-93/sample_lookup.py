"""Kernel-timing sample with the local rows built in Lean from shared tables.

sample.py passes each record's local row (383 lanes) as data. Here the Lean side
computes it from two shared tables, which is the format a full certificate would use:
`payTable` (PAY[r][d], 16-bit lanes at r*136+d) and `hTable` (HEIGHT[r], 20-bit lanes).
A record is only (n, i, shift segments, cuts).

For lane o = l - 191 (r = |o|) and one segment [a, b] of shift values, the image
interval [a+o, b+o] is first intersected with [0, n]. If the intersection is empty the
lane takes the absent-map entry 2K. Otherwise the depth min(x, n-x) is concave on it, so
its minimum is min(max(a+o,0), max(n-b-o,0)), and PAY is nonincreasing in the depth, so
the worst opponent is PAY[r][min(135, that)]. Records whose shift indices straddle the
gap of the shift list (n > 654) have two segments, and the worst is the larger one.

Every emitted record gets three theorems, all by `decide +kernel`:
  row<k>_eq   : localRowOf ... = row<k>   (the Python oracle row of sample.local_row,
                                           which takes the full maximum over shifts)
  cost<k>_eq  : cost tables n i (localRowOf ...) cuts = pyCost<k>
  check<k>    : check tables n i (localRowOf ...) cuts limit = true

Usage: [TABLE_CHECKS=k] [ROW_EQ=0|1] python3 -B sample_lookup.py OUT.lean SPEC ...
(SPEC as in sample.py; TABLE_CHECKS one-time row checks are emitted for the first k rows.)

The measured sample (kernel-times-lookup.tsv, PLAN.md):
  TABLE_CHECKS=0 ROW_EQ=0 python3 -B sample_lookup.py $TMPDIR/New.lean $(cat lookup-specs.txt)
  TABLE_CHECKS=40 ROW_EQ=1 python3 -B sample_lookup.py $TMPDIR/Row.lean $(cat lookup-specs.txt)
  python3 -B sample.py $TMPDIR/Old.lean $(cat lookup-specs.txt)      # rows as literals
  (from the repo root) lake env lean -j1 -Dprofiler=true -Dprofiler.threshold=1 $TMPDIR/New.lean
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sample as SM  # noqa: E402
import numpy as np  # noqa: E402

C = SM.C
REACH = SM.W + C.DEPTH  # 327

LOOKUP = r'''
/- Explicit `Nat` functions and `cond` throughout: the generic `min`, `max`, `^` and
`if` go through Mathlib's order and monoid instances, which the kernel unfolds slowly. -/

/-- `PAY[r][d]`, 16-bit lanes at `r*136+d`. -/
def payAt (pay r d : Nat) : Nat :=
  Nat.land (Nat.shiftRight pay (Nat.mul 16 (Nat.add (Nat.mul r 136) d))) 65535

/-- `HEIGHT[r]`, 20-bit lanes. -/
def hAt (hk r : Nat) : Nat := Nat.land (Nat.shiftRight hk (Nat.mul 20 r)) 1048575

/-- Worst opponent plus one of the shift segment `[a, b]` at lane `l` (offset `l - 191`),
or `0` if the image interval misses `[0, n]`. -/
def segWorst (pay n a b r l : Nat) : Nat :=
  cond (Nat.blt (Nat.add b l) 191 || Nat.blt (Nat.add n 191) (Nat.add a l)) 0
    (Nat.add (payAt pay r (Nat.min 135
      (Nat.min (Nat.sub (Nat.add a l) 191) (Nat.sub (Nat.add n 191) (Nat.add b l))))) 1)

/-- One lane; `sd = min(135, i, n-i)` is the clipped depth of the center. -/
def localLane (pay hk n sd : Nat) (segs : List (Nat × Nat)) (l : Nat) : Nat :=
  forceN (cond (Nat.ble 191 l) (Nat.sub l 191) (Nat.sub 191 l)) fun r =>
  forceN (hAt hk r) fun k =>
  forceN (segs.foldl (fun acc s => Nat.max acc (segWorst pay n s.1 s.2 r l)) 0) fun w =>
    cond (Nat.beq w 0) (Nat.mul 2 k)
      (Nat.min (Nat.mul 2 k) (Nat.sub (Nat.add k (payAt pay r sd)) (Nat.sub w 1)))

/-- The packed local row (383 lanes, offsets -191..191). -/
def localRowOf (pay hk n i : Nat) (segs : List (Nat × Nat)) : Nat :=
  forceN (Nat.min 135 (Nat.min i (Nat.sub n i))) fun sd =>
  Nat.rec 0 (fun l acc => forceN acc fun acc =>
    Nat.add acc (Nat.shiftLeft (localLane pay hk n sd segs l) (Nat.mul 96 l))) 383

/- ## Lane-parallel assembly from shared table rows (the proposed format)

`lrowA a`: lane `l` holds `PAY[|l-191|][min 135 (max 0 (a+l-191))]`; `rrowT t`: lane `l`
holds `PAY[|l-191|][min 135 (max 0 (t+191-l))]`; `crowD d`: `PAY[|l-191|][d]`; `krow`:
`HEIGHT[|l-191|]`. Each table row is one constant, checked once against `payTable`. -/

/-- Full 96-bit lanes `lo ≤ l < hi`. -/
def laneMask (lo hi : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 hi)) (Nat.shiftLeft 1 (Nat.mul 96 lo))

/-- Lanes whose image interval meets `[0, n]` for the shift segment `[a, b]`. -/
def segMask (n a b : Nat) : Nat :=
  laneMask (Nat.sub 191 b) (Nat.min 383 (Nat.sub (Nat.add n 192) a))

def laneMax (one x y : Nat) : Nat := Nat.add y (positiveDiff one x y (2^21-1))

/-- One-time checks of the table rows against `payTable` and `hTable`, lane by lane. -/
def laneR (l : Nat) : Nat := cond (Nat.ble 191 l) (Nat.sub l 191) (Nat.sub 191 l)
def tabRow (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun l acc => forceN acc fun acc => Nat.add acc (Nat.shiftLeft (f l) (Nat.mul 96 l))) 383
def tabL (a : Nat) : Nat :=
  tabRow fun l => payAt payTable (laneR l) (Nat.min 135 (Nat.sub (Nat.add a l) 191))
def tabR (t : Nat) : Nat :=
  tabRow fun l => payAt payTable (laneR l) (Nat.min 135 (Nat.sub (Nat.add t 191) l))
def tabC (d : Nat) : Nat := tabRow fun l => payAt payTable (laneR l) d
def tabK : Nat := tabRow fun l => hAt hTable (laneR l)

/-- The local row from table rows: `worst` is the masked lane maximum over segments;
`min(2K, K + C - worst)` on covered lanes and `2K` on the rest. -/
def assemble (one krow crow : Nat) (segs : List (Nat × Nat × Nat)) : Nat :=
  forceN (segs.foldl (fun acc s => Nat.lor acc s.2.2) 0) fun cover =>
  forceN (segs.foldl (fun acc s => laneMax one acc (Nat.land (laneMax one s.1 s.2.1) s.2.2)) 0)
    fun worst =>
  forceN (Nat.mul 2 krow) fun k2 =>
  forceN (positiveDiff one (Nat.add krow crow) worst (2^21-1)) fun y =>
  forceN (Nat.sub y (positiveDiff one y k2 (2^21-1))) fun loc =>
    Nat.lor (Nat.land loc cover) (Nat.land k2 (Nat.xor (low 383) cover))
'''


def segments(n, lo, hi):
    """Shift values of the shift-list indices lo..hi, as at most two segments."""
    if n <= 2 * REACH:
        return [(lo, hi)]
    segs = []
    if lo <= REACH:
        segs.append((lo, min(hi, REACH)))
    if hi > REACH:
        a = max(lo, REACH + 1)
        segs.append((n - 2 * REACH + a, n - 2 * REACH + hi))
    return segs


def pack_lanes(vals, bits):
    return sum(int(v) << (bits * t) for t, v in enumerate(vals))


def table_rows():
    """Python twins of lrowA, rrowT, crowD, krow (lane l, offset l - 191)."""
    r = abs(np.arange(383) - 191)
    l = np.arange(383)
    PAY = C.PAY
    L = lambda a: PAY[r, np.minimum(135, np.maximum(0, a + l - 191))]
    R = lambda t: PAY[r, np.minimum(135, np.maximum(0, t + 191 - l))]
    D = lambda d: PAY[r, np.full(383, d)]
    return L, R, D, C.HEIGHT[r]


def assemble_py(n, i, segs):
    L, R, D, K = table_rows()
    sd = min(135, i, n - i)
    worst = np.zeros(383, dtype=np.int64)
    cover = np.zeros(383, dtype=bool)
    for a, b in segs:
        lo, hi = max(0, 191 - b), min(383, n + 192 - a)
        m = np.zeros(383, dtype=bool)
        m[lo:hi] = True
        worst = np.maximum(worst, np.where(m, np.maximum(L(min(a, 326)), R(min(n - b, 326))), 0))
        cover |= m
    loc = np.minimum(2 * K, np.maximum(0, K + D(sd) - worst))
    return np.where(cover, loc, 2 * K)


def main():
    out = sys.argv[1]
    import os
    nchecks = int(os.environ.get('TABLE_CHECKS', '3'))
    roweq = os.environ.get('ROW_EQ', '1') == '1'
    recs = []
    for spec in sys.argv[2:]:
        parts = spec.split(':')
        cuts = [int(x) for x in parts[4].split(',')] if len(parts) > 4 and parts[4] else []
        if parts[2] == 'auto':
            n, i, take = int(parts[0]), int(parts[1]), int(parts[3])
            for lo, hi in SM.leaves(n, i, cuts)[:take]:
                recs.append((n, i, lo, hi, cuts))
        else:
            n, i, lo, hi = map(int, parts[:4])
            recs.append((n, i, lo, hi, cuts))
    L, R, D, K = table_rows()
    lines = [SM.HEADER]
    pay = pack_lanes([C.PAY[r, d] for r in range(C.PAY.shape[0]) for d in range(C.DEPTH + 1)], 16)
    hk = pack_lanes(C.HEIGHT, 20)
    lines.append(f"def payTable : Nat := 0x{pay:x}\n")
    lines.append(f"def hTable : Nat := 0x{hk:x}\n")
    lines.append(LOOKUP)
    lines.append(f"def tables : Tables where\n  t146 := 0x{SM.tent(146):x}\n  r146 := {SM.recip(146, 737)}\n  t := [")
    lines.append(",\n".join(f"    (0x{SM.tent(k):x}, {SM.recip(k, w)})" for k, w in C.WINDOWS) + "]\n")
    lines.append(f"def krow : Nat := 0x{SM.pack(K):x}\n")
    lines.append("theorem krow_ok : krow = tabK := by decide +kernel\n")
    done = set()
    body = []
    for idx, (n, i, lo, hi, cuts) in enumerate(recs):
        local = SM.local_row(n, i, lo, hi)
        segs = segments(n, lo, hi)
        twin = assemble_py(n, i, segs)
        assert (twin == local).all(), (n, i, lo, hi)
        cost = SM.python_cost(n, i, local, cuts)
        limit = ((n - C.MESH * C.BETA) * C.DIAGONAL * C.CHARGE_UNIT**2).__floor__()
        sd = min(135, i, n - i)
        need = [('crow', sd, D)] + [x for a, b in segs for x in
                                     (('lrow', min(a, 326), L), ('rrow', min(n - b, 326), R))]
        for kind, v, f in need:
            if (kind, v) not in done:
                done.add((kind, v))
                lines.append(f"def {kind}{v} : Nat := 0x{SM.pack(f(v)):x}\n")
                if len(done) <= nchecks:
                    tab = {'crow': 'tabC', 'lrow': 'tabL', 'rrow': 'tabR'}[kind]
                    lines.append(f"theorem {kind}{v}_ok : {kind}{v} = {tab} {v} := by decide +kernel\n")
        sl = "[" + ", ".join(f"(lrow{min(a, 326)}, rrow{min(n - b, 326)}, segMask {n} {a} {b})"
                             for a, b in segs) + "]"
        print(f"record {idx}: n={n} i={i} lo={lo} hi={hi} segs={segs} cuts={cuts} "
              f"python_cost={cost} limit={limit} ok={cost <= limit}")
        row = f"(assemble (ones 383) krow crow{sd} {sl})"
        body.append(f"def row{idx} : Nat := 0x{SM.pack(local):x}\n")
        if roweq:
            body.append(f"theorem row{idx}_eq : {row} = row{idx} := by decide +kernel\n")
        body.append(f"/-- Python cost {cost}. -/\ndef pyCost{idx} : Nat := {cost}\n")
        body.append(f"theorem cost{idx}_eq : cost tables {n} {i} {row} {cuts} = pyCost{idx} := by decide +kernel\n")
        body.append(f"theorem check{idx} : check tables {n} {i} {row} {cuts} {limit} = true := by decide +kernel\n")
    lines += body
    lines.append("end Gap93Sample\n")
    with open(out, 'w') as f:
        f.write("\n".join(lines))
    print(f"table rows emitted: {len(done)}")


if __name__ == "__main__":
    main()
