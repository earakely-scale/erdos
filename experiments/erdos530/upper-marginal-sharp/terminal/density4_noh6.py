#!/usr/bin/env python3
"""DENSITY4_NOH6 (Erdős #530, BOUND part P6s): a slot rule with no m=6 cross-pool coincidences.

Rule (DENSITY4_NOH6.md, Theorem 1). Keep density4_random's labels D_j and record regions (made by
density4_random.make_pool, imported unchanged, with the same rng stream as density4_random.make_host).
Change only the wheel block of each pool:
  * slot sigma_j = c * u_j with c = 2*S_max + 1 (S_max = max_j S_j) and u_0 < ... < u_{k-1} the first
    k primes >= base (base starts at w = T - h);
  * positions pos_j: a w-subset of range(P), drawn greedily at random, pairwise distinct mod u_i for
    every i != j. If some pool gets stuck, base grows by ceil(w/4) and all pools are redrawn.
Rows are omega + sigma_j*p + D_j[x] with omega recomputed from the new wheel width, exactly as in
make_pool. The host is assembled as in density4_random.make_host (lines copied; only the pools differ).

Per row (DENSITY4_RANDOM's k >= 2 rows, h = 3 grid, seed 1): density4_random.replay is run unchanged
with this make_host patched in (same P search, lex replay, 5 more orders, asserts). Then, at the accepted
layout, every wheel pair of every pool is enumerated with density4_hdist.pair_stats (unchanged; the
pool dicts carry the new slots) and h6 = 0, h1 = 0, no Delta=0 event are asserted, the realised
cross-pool ww load (density4_hdist.realised_max_load, every site pair) is asserted 0, and M, t, ratio,
max initial loads and P are put beside density4_random.log's values.
stdlib only; run with python3 -IB and assertions on.  `density4_noh6.py L k` runs one row.
"""
import re
import sys
import time
from itertools import combinations
from collections import Counter
from math import comb
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import density4_random as d4r  # noqa: E402
import density4_hdist as d4h  # noqa: E402
from density2 import next_prime  # noqa: E402

ROWS_ALL = [(6, 2), (6, 4), (6, 8), (8, 2), (8, 4), (10, 2), (10, 4)]
ROWS = ROWS_ALL if len(sys.argv) < 3 else [(int(sys.argv[1]), int(sys.argv[2]))]
LAST = {}


def primes_from(base, k):
    out, x = [], base
    while len(out) < k:
        x = next_prime(x)
        out.append(x)
        x += 1
    return out


def draw_positions(prng, P, w, mods):
    """Greedy random w-subset of range(P), pairwise distinct mod every m in mods; None if stuck."""
    taken, res = set(), [set() for _ in mods]
    for _ in range(w):
        x = None
        for _ in range(4000):
            y = prng.randrange(P)
            if y not in taken and all(y % m not in r for m, r in zip(mods, res)):
                x = y
                break
        if x is None:
            free = [y for y in range(P) if y not in taken and all(y % m not in r for m, r in zip(mods, res))]
            if not free:
                return None
            x = prng.choice(free)
        taken.add(x)
        for m, r in zip(mods, res):
            r.add(x % m)
    return sorted(taken)


def rebuild_wheel(pl, slot, pos):
    """make_pool's wheel lines with a new slot and positions; region, marks, helpers kept."""
    D, S = pl["D"], pl["S"]
    kind = {x: kd for x, kd in pl["kind"].items() if kd[0] != "wheel"}
    # rho exactly as make_pool: rho = Rr*max(A_REGION) + bw, with marks u = Rr*A[e] + step*max(B)
    hh = len(pl["helpers"]) // len(pl["marks"])
    step = S + 1
    qh = next_prime(hh + 1)
    B = [2 * qh * j + j * j % qh for j in range(hh + 1)]
    bw = S + 2 * step * max(B)
    Rr = 2 * bw + 1
    A_max = max((u - step * max(B)) // Rr for u, _ in pl["marks"])
    rho = Rr * A_max + bw
    W_old = (2 * S + 1) * max(pl["pos"]) + S
    assert pl["rows"][0][0] == max(W_old, rho) + rho + 1 + (2 * S + 1) * pl["pos"][0]  # same omega formula
    W = slot * max(pos) + S
    omega = max(W, rho) + rho + 1
    rows = []
    for p in pos:
        r = tuple(omega + slot * p + D[x] for x in range(6))
        rows.append(r)
        for v in r:
            kind[v] = ("wheel", p)
    assert len(kind) == 2 * (len(pl["marks"]) + len(pl["helpers"])) + 6 * len(rows)
    return dict(pl, pos=pos, rows=rows, kind=kind, width=max(kind), slot=slot)


def make_host(level, table, k, hh, P, seed):
    T = d4r.thresholds(level, table)[3]
    w = T - hh
    rng = Random(f"density4:{level}:{table}:{k}:{hh}:{P}:{seed}")
    used, tused = set(), set()
    orig = [d4r.make_pool(rng, T, hh, P, 31, used, tused) for _ in range(k)]
    c = 2 * max(pl["S"] for pl in orig) + 1
    prng = Random(f"density4_noh6:{level}:{table}:{k}:{hh}:{P}:{seed}")
    base = w
    while True:
        u = primes_from(base, k)
        pos = [draw_positions(prng, P, w, [u[i] for i in range(k) if i != j]) for j in range(k)]
        if all(p is not None for p in pos):
            break
        base += -(-w // 4)
    pools = [rebuild_wheel(pl, c * u[j], pos[j]) for j, pl in enumerate(orig)]
    # ---- lines below copied from density4_random.make_host (pool assembly), unchanged ----
    R = 2 * max(pl["width"] for pl in pools) + 1
    q = next_prime(k)
    idx = [2 * q * i + i * i % q for i in range(k)]
    assert d4r.is_sidon(idx)
    H = dict(T=T, hh=hh, w=T - hh, P=P, S=max(pl["S"] for pl in pools), R=R, idx=idx, k=k, marks=[], helpers=[], rows=[],
             kind={}, blocks=[])
    for b, (pl, a) in enumerate(zip(pools, idx)):
        sh = 1 + R * a
        blk = []
        for x, kd in pl["kind"].items():
            H["kind"][sh + x] = (kd[0], b) + kd[1:]
            blk.append(sh + x)
        H["blocks"].append(sorted(blk))
        H["marks"] += [(sh + u_, sh + v) for u_, v in pl["marks"]]
        H["helpers"] += [(sh + u_, sh + v) for u_, v in pl["helpers"]]
        H["rows"] += [tuple(sh + v for v in r) for r in pl["rows"]]
    H["host"] = set(H["kind"])
    H["target"] = {v for pr in H["marks"] for v in pr}
    H["labels"] = [pl["D"] for pl in pools]
    assert d4r.is_sidon(H["target"])
    # ---- end of copied lines ----
    H["noh6"] = dict(c=c, u=u, base=base, slots=[pl["slot"] for pl in pools], pos=pos)
    return H


_orig_search = d4r.search


def search_keep(level, table, k, seed):
    out = _orig_search(level, table, k, seed)
    LAST["H"], LAST["mx"] = out[0], out[2]
    return out


d4r.make_host = make_host       # used by density4_random.search (module global lookup)
d4r.search = search_keep        # used by density4_random.replay


def pools_of(H):
    """density4_hdist pool dicts with this layout's slots (pair_stats/decompose read pl['slot'])."""
    k, info = H["k"], H["noh6"]
    rows = [[] for _ in range(k)]
    for r in H["rows"]:
        rows[H["kind"][r[0]][1]].append(r)
    out = []
    for b in range(k):
        D, slot = H["labels"][b], info["slots"][b]
        assert slot >= 2 * D[-1] + 1
        rs = sorted(rows[b])
        pos = []
        for r in rs:
            assert tuple(x - r[0] for x in r) == tuple(D)
            assert (r[0] - rs[0][0]) % slot == 0
            pos.append((r[0] - rs[0][0]) // slot)
        assert [p - pos[0] for p in pos] == [p - info["pos"][b][0] for p in info["pos"][b]]
        sites = sorted(x for r in rs for x in r)
        out.append(dict(D=D, S=D[-1], slot=slot, pos=pos, posset=set(pos), sites=sites, siteset=set(sites),
                        diff=d4r.diffs(D), w_same=len(pos)))
    return out


def logged_random():
    """density4_random.log per (L, k): P, M, t, ratio, max initial loads."""
    out, cur = {}, None
    for line in (HERE / "density4_random.log").read_text().splitlines():
        m = re.match(r"random L=(\d+) table=ordinary k=(\d+)", line)
        if m:
            cur = (int(m[1]), int(m[2]))
            out[cur] = {}
        elif "chosen:" in line:
            out[cur]["P"] = int(re.search(r" P=(\d+)", line)[1])
        elif "max initial loads:" in line:
            out[cur]["mx"] = line.split(":", 1)[1].split("(")[0].strip()
        elif "RESULT" in line:
            m = re.search(r"t=(\d+) M=(\d+) t/\(MV\)\^\(1/3\)=([0-9.]+)", line)
            out[cur].update(t=int(m[1]), M=int(m[2]), ratio=float(m[3]))
    return out


def at_fixed_P(L, k, r0, hh=3, seed=1):
    """The rule's layout at density4_random's accepted P (same hh, seed), tested exactly as one
    candidate of density4_random.search: initial pair loads, then (if they pass) the lex replay."""
    P0 = r0["P"]
    H = make_host(L, "ordinary", k, hh, P0, seed)
    info = H["noh6"]
    T, V = d4r.thresholds(L, "ordinary")[3:]
    w = H["w"]
    pools = pools_of(H)
    for j, pl in enumerate(pools):
        for i, q in enumerate(info["u"]):
            if i != j:
                assert len({p % q for p in pl["pos"]}) == w
    npairs, h6max, h1max, g0tot = 0, 0, 0, 0
    for j in range(k):
        cnt, g0 = d4h.pair_stats(pools, j)
        npairs += sum(cnt.values())
        h1max = max([h1max] + [a for (a, b, s) in cnt])
        h6max = max([h6max] + [b for (a, b, s) in cnt])
        g0tot += g0
    assert npairs == k * comb(6 * w, 2)
    assert h6max == 0 and h1max == 0 and g0tot == 0
    lp, arg, nge = d4h.realised_max_load(pools, 1)
    assert lp == 0 and nge == 0
    ref = d4r.BlockRefiner(H, L, "ordinary")
    bad, mx = d4r.initial_loads(ref, H)
    if bad:
        bycls = Counter()
        for p, ld in bad:
            ka, kb = H["kind"][p[0]], H["kind"][p[1]]
            same = ka[0] == kb[0] == "wheel" and ka[1] == kb[1] and ka[2] == kb[2]
            bycls["wheel_same_position" if same else "other"] += 1
        verdict = f"REJECTED: {len(bad)} pairs with wrong initial load ({dict(sorted(bycls.items()))})"
    else:
        res = ref.run("lex")
        ef, maxv, _ = d4r.end_stats(res, L, "ordinary")
        ok = maxv < V and d4r.lex_ok(H, res)
        verdict = (f"ACCEPTED: initial loads pass, lex replay certified (max end vertex load {maxv}<V={V})" if ok
                   else f"REJECTED: lex replay fails (max end vertex load {maxv}, V={V})")
    M, t = max(H["host"]), len(H["rows"])
    ratio = t / (M * V) ** (1 / 3)
    print(f"  FIXED P={P0} (density4_random's accepted P) L={L} k={k}: noh6 rule c={info['c']} u={info['u']} "
          f"(prime base {info['base']}) slots={info['slots']}")
    print(f"    ASSERTED over all {npairs} wheel pairs: h6=0, h1=0, Delta=0 events=0; "
          f"realised cross-pool ww load max={lp}")
    print(f"    {verdict}")
    print("    max initial loads: " + " ".join(f"{c_.replace(' ', '_')}={v}" for c_, v in sorted(mx.items()))
          + f" (T={T}) | random: {r0['mx']}")
    print(f"    M={M} (random {r0['M']}, x{M / r0['M']:.1f}) t={t} (random {r0['t']}) "
          f"ratio={ratio:.4f} (random {r0['ratio']:.4f}, x{ratio / r0['ratio']:.3f})", flush=True)
    acc = "yes" if verdict.startswith("ACCEPTED") else "no"
    return (L, k, P0, acc, len(bad), M, r0["M"], ratio, r0["ratio"])


def main():
    ref = logged_random()
    summary, fixed = [], []
    for L, k in ROWS:
        t0 = time.time()
        ratio = d4r.replay(L, "ordinary", k)
        H, mx = LAST["H"], LAST["mx"]
        info = H["noh6"]
        T, w, P = H["T"], H["w"], H["P"]
        pools = pools_of(H)
        print(f"  noh6 rule: c={info['c']} u={info['u']} (prime base {info['base']}, w={w}) slots={info['slots']}")
        for j, pl in enumerate(pools):        # the position rule itself
            for i, q in enumerate(info["u"]):
                if i != j:
                    assert len({p % q for p in pl["pos"]}) == w
        npairs, h6max, h1max, g0tot = 0, 0, 0, 0
        for j in range(k):
            cnt, g0 = d4h.pair_stats(pools, j)
            npairs += sum(cnt.values())
            h1max = max([h1max] + [a for (a, b, s) in cnt])
            h6max = max([h6max] + [b for (a, b, s) in cnt])
            g0tot += g0
        assert npairs == k * comb(6 * w, 2)
        assert h6max == 0 and h1max == 0 and g0tot == 0
        lp, arg, nge = d4h.realised_max_load(pools, 1)
        assert lp == 0 and nge == 0
        print(f"  ASSERTED over all {npairs} wheel pairs: h6=0, h1=0, Delta=0 events=0; "
              f"realised cross-pool ww load max={lp} (every site pair)")
        M, t = max(H["host"]), len(H["rows"])
        r0 = ref[(L, k)]
        print(f"  COMPARE L={L} k={k}: P={P} (random {r0['P']}) M={M} (random {r0['M']}, x{M / r0['M']:.1f}) "
              f"t={t} (random {r0['t']}) ratio={ratio:.4f} (random {r0['ratio']:.4f}, x{ratio / r0['ratio']:.3f})")
        print("  max initial loads: " + " ".join(f"{c_.replace(' ', '_')}={v}" for c_, v in sorted(mx.items()))
              + f" | random: {r0['mx']}", flush=True)
        summary.append((L, k, P, r0["P"], M, r0["M"], ratio, r0["ratio"], info["u"][0], w))
        fixed.append(at_fixed_P(L, k, r0))
        print(f"row L={L} k={k}: {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print("SUMMARY L k | P (random) | M/M_random | ratio (random) | u_min/w")
    for L, k, P, P0, M, M0, ra, r0, u0, w in summary:
        print(f"  {L} {k} | {P} ({P0}) | {M / M0:.2f} | {ra:.4f} ({r0:.4f}) | {u0}/{w}")
    print("FIXED-P SUMMARY L k | P = random's P | accepted (bad pairs) | M/M_random | ratio (random)")
    for L, k, P0, acc, nbad, M, M0, ra, r0 in fixed:
        print(f"  {L} {k} | {P0} | {acc} ({nbad}) | {M / M0:.2f} | {ra:.4f} ({r0:.4f})")


if __name__ == "__main__":
    main()
