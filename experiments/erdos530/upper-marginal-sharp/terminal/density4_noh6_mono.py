#!/usr/bin/env python3
"""DENSITY4_NOH6_MONO (Erdős #530, BOUND part P6w): why the NOH6 rule's layout at density4_random's P
has 15 same-position wheel pairs at load >= T on rows (6,8) and (10,2) (in each, ten pairs at T+1 and
five at exactly T), and a position rule that fixes it.

density4_noh6 and density4_random are imported unchanged (density4_random.make_host is saved before
density4_noh6 patches it). For each of the seven k >= 2 rows:

  1. Build the NOH6 layout at density4_random's accepted P (density4_noh6.make_host, h=3, seed 1) and
     its BlockRefiner. For EVERY same-position wheel pair {x, y} (row p of pool j, difference e) split
     its four-sets by the other two sites {u, v}:
       par  u, v in one other row of pool j, v - u = e          (within-pool ww, "parallel")
       ap   u, v in two rows p', p'' of pool j, u + v = x + y   (within-pool ww, "sum"; p' + p'' = 2p)
       wr   one of u, v a wheel site of pool j, the other a region site of pool j
       rr   u, v region sites of pool j (record marks or helpers)
       cross  u or v in another pool (this includes every Delta = 0 event)
     and ASSERT par = w - 1, ap = 2 A_j(p), rr = [e is a wheel-edge length], wr = cross = 0, where
     A_j(p) = #{ {p', p''} in pos_j : p' + p'' = 2p, p' != p'' } (3-term APs of pos_j centred at p).
     So the load is w - 1 + 2 A_j(p) + [e edge], the max over the row is w + 2 A_j(p), and the
     layout's max same-position load is w + 2 max A. Lists the bad pairs with their split.
  2. max A of the NOH6 layout at the searched P and of density4_random's own layout at its P,
     checked against the logged wheel_same_position maxima (w + 2 max A).
  3. Fix: the same NOH6 rule with one more position condition, "no position is the centre of two
     3-term APs" (A_j(p) <= 1), patched into density4_noh6.draw_positions; then density4_noh6.at_fixed_P
     (unchanged: initial loads, then lex replay) on all seven rows.
stdlib only; run with python3 -IB and assertions on.
"""
import re
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import density4_random as d4r  # noqa: E402
RANDOM_MAKE_HOST = d4r.make_host          # saved before density4_noh6 patches it
_argv, sys.argv = sys.argv, sys.argv[:1]  # density4_noh6 reads sys.argv at import
import density4_noh6 as n6  # noqa: E402
sys.argv = _argv
from density2 import WHEEL_EDGES  # noqa: E402

ROWS = n6.ROWS_ALL
HH, SEED = 3, 1


def ap_centres(pos):
    """A(p) for every p in pos: number of unordered {p', p''} in pos, p' < p < p'', p' + p'' = 2p."""
    s = set(pos)
    return {p: sum(1 for q in pos if q < p and 2 * p - q in s) for p in pos}


def max_A(H, k):
    return max(max(ap_centres(H_pos).values()) for H_pos in pos_lists(H, k))


def pos_lists(H, k):
    """Positions of each pool, read from its rows' kind tags ("wheel", pool, position)."""
    out = [[] for _ in range(k)]
    for r in H["rows"]:
        out[H["kind"][r[0]][1]].append(H["kind"][r[0]][2])
    return [sorted(p) for p in out]


def logged_same_pos(path, indent):
    """wheel_same_position max per (L, k) from the first 'max initial loads' line of each row block."""
    out, cur = {}, None
    for line in (HERE / path).read_text().splitlines():
        m = re.match(r"random L=(\d+) table=ordinary k=(\d+)", line)
        if m:
            cur = (int(m[1]), int(m[2]))
        elif line.startswith(indent + "max initial loads:") and cur not in out:
            out[cur] = int(re.search(r"wheel_same_position=(\d+)", line)[1])
    return out


def logged_noh6_P():
    out, cur = {}, None
    for line in (HERE / "density4_noh6.log").read_text().splitlines():
        m = re.match(r"random L=(\d+) table=ordinary k=(\d+)", line)
        if m:
            cur = (int(m[1]), int(m[2]))
        elif "chosen:" in line:
            out[cur] = int(re.search(r" P=(\d+)", line)[1])
    return out


def split_row(L, k, P):
    """Part 1 on the NOH6 layout at P: per-pair split of every same-position wheel pair."""
    H = n6.make_host(L, "ordinary", k, HH, P, SEED)
    T, w, kind = H["T"], H["w"], H["kind"]
    ref = d4r.BlockRefiner(H, L, "ordinary")
    bad, mx = d4r.initial_loads(ref, H)
    A = [ap_centres(p) for p in pos_lists(H, k)]
    edge = [{D[max(a, b)] - D[min(a, b)] for a, b in WHEEL_EDGES} for D in H["labels"]]
    n_pairs, worst, bad_rows = 0, Counter(), []
    for r in H["rows"]:
        j, p = kind[r[0]][1], kind[r[0]][2]
        for i1 in range(6):
            for i2 in range(i1 + 1, 6):
                x, y = r[i1], r[i2]
                e = y - x
                cls = Counter()
                for qi in ref.by_pair[(x, y)]:
                    u, v = [z for z in ref.quads[qi] if z not in (x, y)]
                    ku, kv = kind[u], kind[v]
                    if ku[1] != j or kv[1] != j:
                        cls["cross"] += 1
                    elif ku[0] == kv[0] == "wheel":
                        if ku[2] == kv[2] and abs(v - u) == e:
                            cls["par"] += 1
                        else:
                            assert u + v == x + y and ku[2] + kv[2] == 2 * p and ku[2] != kv[2]
                            cls["ap"] += 1
                    elif "wheel" in (ku[0], kv[0]):
                        cls["wr"] += 1
                    else:
                        cls["rr"] += 1
                ld = len(ref.by_pair[(x, y)])
                m_e = int(e in edge[j])
                assert cls["par"] == w - 1 and cls["ap"] == 2 * A[j][p], (L, k, cls, A[j][p])
                assert cls["rr"] == m_e and cls["wr"] == 0 and cls["cross"] == 0, (L, k, cls)
                assert ld == w - 1 + 2 * A[j][p] + m_e
                n_pairs += 1
                worst[(j, p)] = max(worst[(j, p)], ld)
                if ld >= T:
                    bad_rows.append((j, p, x, y, e, ld, cls["par"], cls["ap"], cls["rr"], cls["wr"], cls["cross"]))
    assert n_pairs == 15 * len(H["rows"])
    mA = max(max(a.values()) for a in A)
    assert mx["wheel same position"] == w + 2 * mA
    nbad_same = sum(1 for p_, ld in bad if kind[p_[0]][0] == kind[p_[1]][0] == "wheel"
                    and kind[p_[0]][1:3] == kind[p_[1]][1:3])
    assert nbad_same == len(bad_rows) and len(bad) == len(bad_rows)
    hist = Counter(a for aj in A for a in aj.values())
    print(f"  PART1 NOH6 layout at P={P}: T={T} w={w}; split ASSERTED on all {n_pairs} same-position pairs: "
          f"load = (w-1) par + 2A(p) ap + [e edge] rr, wr = cross = 0")
    print(f"    A(p) histogram over all {sum(hist.values())} rows: {dict(sorted(hist.items()))}; max A={mA}; "
          f"max same-position load = w + 2 max A = {w + 2 * mA} (T={T})")
    print(f"    pairs with load >= T: {len(bad_rows)} (all same-position: {len(bad) == nbad_same})")
    S = Counter((j, p) for j, p, *_ in bad_rows)
    for (j, p), n in sorted(S.items()):
        pos = pos_lists(H, k)[j]
        s = set(pos)
        aps = sorted((q, 2 * p - q) for q in pos if q < p and 2 * p - q in s)
        print(f"    pool {j} row at position p={p}: {n} pairs; APs centred at p: {aps}")
    for j, p, x, y, e, ld, par, ap, rr, wr, cr in sorted(bad_rows, key=lambda t: (t[0], t[1], t[4])):
        print(f"      pool={j} p={p} sites=({x},{y}) delta={e} load={ld} = par {par} + ap {ap} + rr {rr} "
              f"+ wr {wr} + cross {cr}")
    return mA, len(bad_rows)


def draw_positions_mid(prng, P, w, mods):
    """density4_noh6.draw_positions plus: no position is the centre of two 3-term APs of the set."""
    taken, res, cnt = set(), [set() for _ in mods], Counter()

    def ok(y):
        if y in taken or any(y % m in r for m, r in zip(mods, res)):
            return False
        add = Counter()
        for x in taken:
            if (x + y) % 2 == 0 and (x + y) // 2 in taken:
                add[(x + y) // 2] += 1
        add[y] = sum(1 for x in taken if x < y and 2 * y - x in taken)
        return all(cnt[c] + a <= 1 for c, a in add.items())

    for _ in range(w):
        x = None
        for _ in range(4000):
            y = prng.randrange(P)
            if ok(y):
                x = y
                break
        if x is None:
            free = [y for y in range(P) if ok(y)]
            if not free:
                return None
            x = prng.choice(free)
        for t in list(taken):
            if (t + x) % 2 == 0 and (t + x) // 2 in taken:
                cnt[(t + x) // 2] += 1
        cnt[x] = sum(1 for t in taken if t < x and 2 * x - t in taken)
        taken.add(x)
        for m, r in zip(mods, res):
            r.add(x % m)
    out = sorted(taken)
    assert max(ap_centres(out).values()) <= 1
    return out


def main():
    ref = n6.logged_random()
    rnd_same = logged_same_pos("density4_random.log", "  ")
    noh_same = logged_same_pos("density4_noh6.log", "  ")
    noh_P = logged_noh6_P()
    part2 = []
    print("PART 1+2: the NOH6 rule's layouts (density4_noh6.make_host, unchanged)")
    for L, k in ROWS:
        t0 = time.time()
        P0 = ref[(L, k)]["P"]
        print(f"row L={L} k={k} (density4_random's P={P0})")
        mA0, nbad = split_row(L, k, P0)
        w = d4r.thresholds(L, "ordinary")[3] - HH
        Hs = n6.make_host(L, "ordinary", k, HH, noh_P[(L, k)], SEED)
        mAs = max_A(Hs, k)
        assert noh_same[(L, k)] == w + 2 * mAs
        Hr = RANDOM_MAKE_HOST(L, "ordinary", k, HH, P0, SEED)
        mAr = max_A(Hr, k)
        part2.append((L, k, P0, mA0, nbad, noh_P[(L, k)], mAs, noh_same[(L, k)], mAr, rnd_same[(L, k)], w))
        print(f"  PART2 max A: NOH6 at searched P={noh_P[(L, k)]}: {mAs} (logged same-position max "
              f"{noh_same[(L, k)]} = w + 2A ASSERTED); density4_random's own layout at P={P0}: {mAr} "
              f"(logged same-position max {rnd_same[(L, k)]})", flush=True)
        print(f"row L={L} k={k} part 1+2: {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print("PART 3: NOH6 rule + midpoint rule (A_j(p) <= 1), at density4_random's P, tested by "
          "density4_noh6.at_fixed_P")
    n6.draw_positions = draw_positions_mid
    fixed = []
    for L, k in ROWS:
        t0 = time.time()
        out = n6.at_fixed_P(L, k, ref[(L, k)])
        H = n6.make_host(L, "ordinary", k, HH, ref[(L, k)]["P"], SEED)
        mA = max_A(H, k)
        assert mA <= 1
        print(f"    midpoint rule: max A = {mA}", flush=True)
        fixed.append(out + (mA,))
        print(f"row L={L} k={k} part 3: {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print("SUMMARY L k | P | NOH6@P: maxA, pairs>=T | NOH6@searched P: maxA (logged same-pos max) | "
          "random@P: maxA (logged same-pos max) | w")
    for L, k, P0, mA0, nbad, Ps, mAs, ns, mAr, rs, w in part2:
        print(f"  {L} {k} | {P0} | {mA0}, {nbad} | P={Ps}: {mAs} ({ns}) | {mAr} ({rs}) | {w}")
    print("FIX SUMMARY L k | P | accepted (bad pairs) | max A | M/M_random | ratio (random)")
    for L, k, P0, acc, nbad, M, M0, ra, r0, mA in fixed:
        print(f"  {L} {k} | {P0} | {acc} ({nbad}) | {mA} | {M / M0:.2f} | {ra:.4f} ({r0:.4f})")


if __name__ == "__main__":
    main()
