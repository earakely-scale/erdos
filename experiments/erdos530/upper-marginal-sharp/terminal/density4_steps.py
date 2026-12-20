"""Helper steps with at most one s-family per delta (Erdős #530, BOUND part P6t; see DENSITY4_STEPS.md).

DENSITY4_WR Lemma B2 bounds sum_{j' != j} rr_{j'}(delta) by 10h(h+1) + 2(h+1)N(delta): the s-family
part comes from delta = s_{j'} * b (b in (B-B)_{>0}) hitting several pools at once, with the helper
step s_j = S_j + 1. Here pool j gets the step

    s_j = the least prime > max(S_j, max B) not used by pools 0..j-1   (STEPS rule)

so s_{j'} b = s_{j''} b' (j' != j'') would force s_{j'} | b' with 0 < b' <= max B < s_{j'}.

The script takes DENSITY4_WR's layouts unchanged (density4_wr.layout_logged / layout_greedy: same
rulers, positions and omega rule) and redraws only each pool's record region with the new step
(Rr changes, so the block index set A_j is redrawn from a fixed seed). For the old (WR) and the new
layout of every row it
  * asserts, for the new layout, that the s-family difference sets {s_j b} of the pools are
    pairwise disjoint (all delta, not only wheel pairs) and that each pool has exactly 20 region
    pairs at each of its s-family differences;
  * for every pool j, every distinct drawn wheel-pair difference delta of pool j and every j' != j:
    asserts the direct rr count equals DENSITY4_WR Lemma B1 (density4_wr.rr_formula) and, for the
    new layout, that at most one j' is an s-family hit and
        sum_{j'} rr_{j'}(delta) <= 20 + 2(h+1) N(delta)   (Lemma S2);
  * reports max sum rr and max sum wr over drawn wheel pairs, max sum rr over realizable delta,
    the most s-family hits at one drawn delta, and rho_j, width, M = max host site, old vs new.

Run: python3 -IB density4_steps.py > density4_steps.log   (assertions on; times go to stderr)
"""
from collections import Counter
from pathlib import Path
from random import Random
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_wr as wr
from density4_random import draw_region, diffs, next_prime, WHEEL_EDGES


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def new_steps(pools):
    """The STEPS rule, in pool order."""
    used, out = set(), []
    for pl in pools:
        q = max(pl["S"], max(pl["B"])) + 1
        while not is_prime(q) or q in used:
            q += 1
        used.add(q)
        out.append(q)
    return out


def restep(old, steps, tag):
    """Same D, pos, P, h as the WR pool; helper step from `steps`; region redrawn; WR's omega rule."""
    rng = Random(f"density4_steps:{tag}")
    tused = set()
    pools = []
    for pl, step in zip(old, steps):
        D, S, hh, P, pos = pl["D"], pl["S"], pl["hh"], pl["P"], pl["pos"]
        slot = 2 * S + 1
        assert step > S and step > max(pl["B"]) and is_prime(step)
        B = pl["B"]
        bw = S + 2 * step * max(B)
        Rr = 2 * bw + 1
        WE = [tuple(sorted(e)) for e in WHEEL_EDGES]
        lengths = [D[y] - D[x] for x, y in WE]
        assert lengths == pl["lengths"]
        A = draw_region(rng, Rr, step * max(B), lengths, tused)
        rho = Rr * max(A) + bw
        Wmax = slot * (P - 1) + S
        omega = max(Wmax, rho) + rho + 1
        c = step * max(B)
        region = []
        for e, d in enumerate(lengths):
            u = Rr * A[e] + c
            region += [u - step * b for b in B] + [u + d + step * b for b in B]
        assert len(set(region)) == len(region) == 20 * (hh + 1)
        assert min(region) >= 0 and max(region) <= rho
        # Lemma S1 prerequisites: every l_e in [1, S] < step, so l_e != 0 mod step and the l_e are
        # distinct mod step
        assert all(1 <= l <= S < step for l in lengths) and len({l % step for l in lengths}) == 10
        wheel = [omega + slot * p + x for p in pos for x in D]
        assert len(set(wheel)) == len(wheel)
        pools.append(dict(D=D, S=S, slot=slot, step=step, pos=pos, B=B, bw=bw, Rr=Rr, lengths=lengths,
                          A=A, rho=rho, omega=omega, c=c, region=region, wheel=wheel, w=pl["w"], hh=hh,
                          P=P, width=omega + Wmax))
    return pools


def host_M(pools):
    """Host extent with WR's reserved widths (width = omega + Wmax) and R = 2*max(width) + 1.
    Returns (occupied M, reserved endpoint, pool fixing R, pool fixing occupied M). Occupied M is the
    largest actual site, 1 + R*a_j + max(wheel_j) (every region site is <= rho_j < omega_j <= min wheel);
    the reserved endpoint is 1 + R*a_j + width_j (wheel slots up to position P-1)."""
    k = len(pools)
    widths = [pl["width"] for pl in pools]
    R = 2 * max(widths) + 1
    q = next_prime(k)
    idx = [2 * q * i + i * i % q for i in range(k)]
    occ = [1 + R * a + max(pl["wheel"]) for a, pl in zip(idx, pools)]
    for pl in pools:
        assert max(pl["region"]) <= pl["rho"] < pl["omega"] <= min(pl["wheel"])
    res = max(1 + R * a + w for a, w in zip(idx, widths))
    return max(occ), res, widths.index(max(widths)), occ.index(max(occ))


def sfam(pl):
    return {pl["step"] * (x - y) for x in pl["B"] for y in pl["B"] if x > y}


def analyse(pools, new):
    k = len(pools)
    hh, P = pools[0]["hh"], pools[0]["P"]
    rrC = [wr.diff_counter(pl["region"]) for pl in pools]
    wrC = [wr.diff_counter(pl["region"], pl["wheel"]) for pl in pools]
    SF = [sfam(pl) for pl in pools]
    for j2 in range(k):                       # each s-family difference carries exactly 20 pairs
        for d in SF[j2]:
            assert rrC[j2][d] == 20
    share = Counter(d for s in SF for d in s)
    max_share = max(share.values())
    if new:                                   # Lemma S2(a): pairwise disjoint, every delta
        assert max_share == 1
    ncase = 0
    rows = []
    worst_hits = 0
    for j, pl in enumerate(pools):
        deltas = set(wr.diff_counter(pl["wheel"]))
        mrr = mwr = 0
        for delta in deltas:
            trr = twr = hits = N = 0
            for j2, p2 in enumerate(pools):
                if j2 == j:
                    continue
                ncase += 1
                rr = rrC[j2].get(delta, 0)
                if delta > p2["rho"]:
                    assert rr == 0
                else:
                    n, bound = wr.rr_formula(p2, delta)
                    assert rr == n and rr <= bound
                if delta in SF[j2]:
                    hits += 1
                    assert rr == 20
                elif rr:
                    assert rr <= 2 * (hh + 1)
                    N += 1
                trr += rr
                twr += wrC[j2].get(delta, 0)
            if new:                           # Lemma S2(b)
                assert hits <= 1 and trr <= 20 + 2 * (hh + 1) * N
            worst_hits = max(worst_hits, hits)
            mrr, mwr = max(mrr, trr), max(mwr, twr)
        # max sum_j' rr over every realizable delta = slot*D + e of pool j (as density4_wr)
        tot = Counter()
        for j2 in range(k):
            if j2 != j:
                tot.update(rrC[j2])
        es = sorted({0} | {s * d for d in diffs(pl["D"]) for s in (1, -1)})
        real = 0
        for dd in tot:
            if tot[dd] > real and any((dd - e) % pl["slot"] == 0 and 0 <= (dd - e) // pl["slot"] < P
                                      and ((dd - e) // pl["slot"] >= 1 or e > 0) for e in es):
                real = tot[dd]
        rows.append((mrr, real, mwr))
    return dict(rows=rows, ncase=ncase, max_share=max_share, worst_hits=worst_hits,
                M=host_M(pools))


def run(name, old):
    t0 = time.time()
    steps = new_steps(old)
    new = restep(old, steps, name)
    k, hh = len(old), old[0]["hh"]
    a, b = analyse(old, False), analyse(new, True)
    assert a["ncase"] == b["ncase"]
    print(f"{name}: k={k} h={hh} P={old[0]['P']} B={old[0]['B']} S={[pl['S'] for pl in old]}", flush=True)
    print(f"  steps old (S+1)={[pl['step'] for pl in old]}", flush=True)
    print(f"  steps new (prime rule)={steps}", flush=True)
    print(f"  {a['ncase']} (delta, j') cases per layout: rr equals Lemma B1 in both, 0 failures; new layout: "
          f"s-family sets pairwise disjoint, <= 1 s-family hit per drawn delta and "
          f"sum rr <= 20 + {2 * (hh + 1)}N(delta) at every drawn delta", flush=True)
    print(f"  most pools sharing one s-family delta (all delta): old={a['max_share']} new={b['max_share']}; "
          f"most s-family hits at one drawn wheel-pair delta: old={a['worst_hits']} new={b['worst_hits']}",
          flush=True)
    for j in range(k):
        (o1, o2, o3), (n1, n2, n3) = a["rows"][j], b["rows"][j]
        po, pn = old[j], new[j]
        print(f"  pool {j} (S={po['S']}): max sum rr drawn {o1} -> {n1}; realizable {o2} -> {n2}; "
              f"max sum wr drawn {o3} -> {n3}; rho {po['rho']} -> {pn['rho']} "
              f"(x{pn['rho'] / po['rho']:.3f}); width {po['width']} -> {pn['width']} "
              f"(x{pn['width'] / po['width']:.3f})", flush=True)
    print(f"  max over pools: sum rr drawn {max(r[0] for r in a['rows'])} -> {max(r[0] for r in b['rows'])}; "
          f"realizable {max(r[1] for r in a['rows'])} -> {max(r[1] for r in b['rows'])}; "
          f"sum wr drawn {max(r[2] for r in a['rows'])} -> {max(r[2] for r in b['rows'])}", flush=True)
    (ao, ar, aR, aM), (bo, br, bR, bM) = a["M"], b["M"]
    print(f"  M (max occupied host site) {ao} -> {bo} (x{bo / ao:.4f}); reserved endpoint {ar} -> {br} "
          f"(x{br / ar:.4f}); R fixed by pool {aR} -> {bR}, max site in pool {aM} -> {bM}", flush=True)
    print(f"time {name} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


def common_step_example():
    """DENSITY4_WR's common-step example, under the new rule: greedy k=16 at delta=6940."""
    old, _ = wr.layout_greedy(6, "ordinary", 16, 3, 9216)
    steps = new_steps(old)
    hits = [j for j, s in enumerate(steps) if 6940 % s == 0 and 6940 // s in
            {x - y for x in old[0]["B"] for y in old[0]["B"] if x > y}]
    print(f"common-step example delta=6940 (greedy k=16): pools with an s-family there under the prime "
          f"rule: {hits}", flush=True)
    assert len(hits) <= 1


if __name__ == "__main__":
    t0 = time.time()
    labs = wr.logged_labels()
    for level, table, k, hh, P in wr.ROWS:
        pools, T = wr.layout_logged(level, table, k, hh, P)
        assert [pl["D"] for pl in pools] == labs[(level, table, k)]
        run(f"logged L={level} {table} k={k}", pools)
    for level, table, k, hh, P in wr.GREEDY_ROWS:
        pools, T = wr.layout_greedy(level, table, k, hh, P)
        run(f"greedy L={level} {table} k={k}", pools)
    common_step_example()
    print(f"time total {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
