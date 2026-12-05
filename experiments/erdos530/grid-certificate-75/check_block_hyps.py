"""Check that the numbers `own` and `partner` of verify.py's `coefficient_bounds` meet the
hypotheses of `le_alloc32ShareNum_block_knots` and `le_alloc32ShareNum_block_radius`
(ErdosSwarm/Erdos530Gap75/GridSpec.lean) on every block of row.json and every offset t <= d.
Profiles are read with constant extension past their last ordinate, as in Lean.
These are the interval bounds of `ShareOK`. Then check the remaining hypotheses of
`numberedLower_of_block` on every block, with the quantities written as in Lean: `kerN`,
`broadN` (direct sums), `xN`, `penN`, offsets `t = s - lowN`, `Y s` the minimum of `xN` over
the nodes `i + t`, `a <= i <= b`, `Z s` the floor of `2*6997*K_t*m_s/(1000*D)`, and the test
`27489508681318400000 + 50000000*penN < 4000*3099999*65536*L + 50000000*sum(Y^2 - (Y-Z)_+^2)`.
`--sample` checks 600 random blocks only."""
import json, random, sys
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

cert = Path(__file__).resolve().parent
V = SimpleNamespace(**run_path(str(cert / "verify.py")))
H = V.HEIGHT

def ext(profile, x):
    vals = profile.values
    return vals[min(x, len(vals)-1)]

D = 282240000
COEF = [(705600, 16), (88200, 32), (137200, 48), (110250, 64), (35280, 80), (181300, 96),
        (36000, 112)]

def kerN(d):
    return sum(c*max(0, w-d) for c, w in COEF)

def witness(record):
    """(L, xN, penN) of a witness, by direct summation."""
    L, bins = record
    bN = [x for x in bins[:-1] for _ in range(8)] + [bins[-1]]
    assert len(bN) == 513
    ker = [kerN(d) for d in range(513)]
    support = [k for k in range(513) if bN[k]]
    broad = [sum(bN[k]*ker[abs(j-k)] for k in support if abs(j-k) < 112) for j in range(513)]
    x = [max(0, L - 16*broad[j]//D) for j in range(513)]
    pen = (1024*sum(bN[j]*broad[j] for j in range(513)) + D-1)//D + sum(v*v for v in x)
    return L, x, pen

def block_test(wit, a, b, m):
    L, x, pen = wit
    lowN, cnt = min(a, 111), min(a, 111) + min(512-b, 111) + 1
    assert lowN <= a and b + cnt <= 513 + lowN
    saved = 0
    for s in range(cnt):
        t = s - lowN
        K = kerN(abs(t)) + (4*D if t == 0 else 0)
        Y = min(x[i+s-lowN] for i in range(a, b+1))
        Z = 2*6997*K*m[t]//(1000*D)
        saved += Y*Y - max(0, Y-Z)**2
    return 27489508681318400000 + 50000000*pen < 4000*3099999*65536*L + 50000000*saved

def main():
    data = json.loads((cert / "row.json").read_text(encoding="ascii"))
    entries = json.loads(V.TABLE.read_text(encoding="ascii"))
    rng = random.Random(75)
    allblocks = [(rid, blk) for rid, blocks in enumerate(data["rows"]) for blk in blocks]
    sample = rng.sample(allblocks, 600) if "--sample" in sys.argv else allblocks
    rows = [V.AllocationRow(e) for e in entries]
    checked = 0
    kinds = {"knots": 0, "radius": 0}
    assert 27489508681318400000 == 500*32002*400*65536**2
    witnesses = {}
    for rid, (a, b, c, d, wid) in sample:
        row = rows[rid]
        r = row.radius
        low, high = max(-V.RANGE, -a), min(V.RANGE, 512-b)
        m = dict(row.coefficient_bounds(a, b, c, d, low, high))
        if wid not in witnesses:
            witnesses[wid] = witness(data["witnesses"][wid])
        assert block_test(witnesses[wid], a, b, m), (rid, a, b, c, d, wid)
        kinds["knots" if r is None else "radius"] += 1
        for t in range(low, high+1):
            if t > d:
                assert m[t] == 2*H
                continue
            band = V.band_index(t)
            own = row.own_minimum(band, a, b, c, d)
            assert 0 <= own <= H
            partner = H + own - m[t]
            # m = H + own - partner exactly (no truncation needed)
            assert partner >= 0 and m[t] == max(0, H + own - partner)
            L = lambda x: ext(row.left[band], x)
            xs = range(max(0, c-t), d-t+1)
            if r is None:
                assert all(own <= L(x) for x in range(a, b+1))
                assert all(L(x) <= partner for x in xs)
            else:
                R = lambda y: ext(row.right[band], y)
                common = row.left[band].values[-1]
                assert common == row.right[band].values[-1] == L(r) == R(r)
                assert all(own <= L(x) for x in range(a, b+1) if x < r)             # h1
                if r <= b:
                    assert all(own <= R(y) for y in range(c, d+1) if y < r)         # h2
                if r <= b and r <= d:
                    assert own <= common                                             # h3
                assert all(L(x) <= partner for x in xs if x < r)                    # p1
                if r + t <= d:
                    assert all(R(y) <= partner for y in range(max(0, a+t), b+t+1) if y < r)  # p2
                if r + t <= d and r <= b + t:
                    assert common <= partner                                         # p3
            checked += 1
    print(f"{len(sample)} blocks ({kinds}), {checked} (block, offset) pairs with t <= d: all hypotheses hold")
    print(f"{len(sample)} blocks, {len(witnesses)} witnesses: the test of numberedLower_of_block holds")

main()
