"""N(delta) in the translated NWR layout as k grows (Erdős #530, BOUND part P6nu; see DENSITY4_NWR_CAP_K.md).

Layout: density4_nwr_cap.translate(density4_wr.layout_greedy(6, "ordinary", k, 3, 9216)), both imported
unchanged. N(delta) for pool j and realizable delta (density4_nwr.realizable) is the number of pools
j' != j with a non-s-family region pair at difference delta (density4_nwr.nons_counter). Translation
moves only wheel sites, so N is the same in the WR and the translated layout; the script asserts that
the region sites and realizable sets agree.

Every non-s-family pair of pool j' is classified (DENSITY4_WR Lemma B1 notation):
  within  -- same record e, opposite sides: delta = l_e + s*beta, beta = b + b' in B + B;
  cross   -- records e != e2: delta = Rr*a + f with a = A_e2 - A_e > 0, |f| <= bw.
For every k the script reports max N, its argmax (pool, delta), the pools j' and the class of each of
their pairs at that delta, and the histogram of N over all (pool, realizable delta). It asserts
N(delta) <= BOUND[k] on every realizable delta, and the paper lemmas of the note:
  (L1) at every delta at most one pool j' has a beta = 0 within-record pair (its l_e = delta is a
       ruler difference, and greedy rulers have disjoint difference sets);
  (L2) the record-mark differences (b = b' = 0) are distinct across pools (draw_region's tused).

Part 2 (run_disj) builds the DISJ layout (DENSITY4_NWR_CAP_K.md section 3) and asserts that the non-s-family
difference sets of distinct pools are disjoint, N(delta) <= 1 on every realizable delta, distinct prime steps,
and reports occupied M against WR and STEPS (all translated).

Run: python3 -IB density4_nwr_cap_k.py > density4_nwr_cap_k.log   (Part 1 k=2..64, Part 2 k=2..32)
     python3 -IB density4_nwr_cap_k.py disj 64 > density4_nwr_cap_k_disj64.log   (Part 2 at k=64)
(assertions on; times on stderr)
"""
from collections import Counter, defaultdict
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_nwr as nwr
import density4_nwr_cap as cap
import density4_wr as wr
import density4_steps as st
from density4_steps import is_prime, host_M
from unittest.mock import patch

KS = [2, 4, 8, 16, 32, 64]
BOUND = {2: 1, 4: 2, 8: 2, 16: 3, 32: 2, 64: 4}   # the reported greedy maxima (DENSITY4_NWR_CAP_K.md §2), pinned:
                                                 # the measured max must equal it, and N <= it is re-asserted on every realizable delta


def classified(pl):
    """delta -> list of (class, data) for every non-s-family region pair of pl."""
    half = pl["hh"] + 1
    reg = pl["region"]
    s, B, Rr, A, L = pl["step"], pl["B"], pl["Rr"], pl["A"], pl["lengths"]
    lab = [(i // (2 * half), (i % (2 * half)) >= half, B[i % half]) for i in range(len(reg))]
    out = defaultdict(list)
    for x in range(len(reg)):
        for y in range(x + 1, len(reg)):
            (e1, side1, b1), (e2, side2, b2) = lab[x], lab[y]
            if (e1, side1) == (e2, side2):
                continue                       # s-family
            d = abs(reg[x] - reg[y])
            if e1 == e2:
                beta = b1 + b2
                assert d == L[e1] + s * beta
                out[d].append(("within", (e1, L[e1], beta)))
            else:
                a = abs(A[e2] - A[e1])
                f = d - Rr * a
                assert abs(f) <= pl["bw"]
                out[d].append(("cross", (min(e1, e2), max(e1, e2), a, f)))
    return out


def run(k):
    t0 = time.time()
    pools, T = wr.layout_greedy(nwr.LEVEL, nwr.TABLE, k, nwr.HH, nwr.P)
    shifted = cap.translate(pools)
    for p, q in zip(pools, shifted):
        assert p["region"] == q["region"] and p["slot"] == q["slot"] and p["D"] == q["D"]
    print(f"k={k}: S={[pl['S'] for pl in shifted]}", flush=True)
    print(f"  rho={[pl['rho'] for pl in shifted]}", flush=True)
    cls = [classified(pl) for pl in shifted]
    for pl, c in zip(shifted, cls):            # same pair set as NWR's direct counter
        ns = nwr.nons_counter(pl)
        assert {d: len(v) for d, v in c.items()} == dict(ns)
    # (L1) beta = 0 within-record differences: at most one pool per delta
    b0 = Counter(d for c in cls for d, v in c.items() if any(t == "within" and x[2] == 0 for t, x in v))
    assert max(b0.values()) == 1
    # (L2) record-mark differences distinct across pools
    marks = Counter()
    for pl in shifted:
        sites = sorted(x for e, d in enumerate(pl["lengths"]) for x in (pl["Rr"] * pl["A"][e] + pl["c"],
                                                                        pl["Rr"] * pl["A"][e] + pl["c"] + d))
        marks.update({y - x for i, x in enumerate(sites) for y in sites[i + 1:]})
    assert max(marks.values()) == 1
    ncount = Counter()
    for c in cls:
        ncount.update(c.keys())
    hist = Counter()
    best = (0, None, None)
    nreal = 0
    for j, pl in enumerate(shifted):
        Rset = set(nwr.realizable(pl))
        nreal += len(Rset)
        npos = 0
        for d, n in ncount.items():
            if d in Rset:
                n -= 1 if d in cls[j] else 0
                if n:
                    hist[n] += 1
                    npos += 1
                if n > best[0] or (n == best[0] and best[1] is not None and (j, d) < (best[1], best[2])):
                    best = (n, j, d)
        hist[0] += len(Rset) - npos
    n, j, d = best
    assert n == BOUND[k], (k, n, BOUND.get(k))   # KeyError-free only for the pinned k; a new k must be added here
    assert sum(hist.values()) == nreal
    for jj in range(len(shifted)):                  # assert the bound on every realizable delta
        Rset = set(nwr.realizable(shifted[jj]))
        for dd, m in ncount.items():
            if dd in Rset:
                assert m - (1 if dd in cls[jj] else 0) <= BOUND[k]
    print(f"  {nreal} (pool, realizable delta) pairs; max N={n} at pool {j} (S={shifted[j]['S']}), delta={d}; "
          f"asserted N <= {BOUND[k]} on all of them", flush=True)
    print(f"  N histogram: {dict(sorted(hist.items()))}", flush=True)
    for j2, c in enumerate(cls):
        if j2 != j and d in c:
            pl = shifted[j2]
            print(f"    pool {j2} (S={pl['S']}, s={pl['step']}, Rr={pl['Rr']}): {c[d]}", flush=True)
    within = sum(1 for j2, c in enumerate(cls) if j2 != j and d in c and any(t == "within" for t, _ in c[d]))
    print(f"  at the argmax: {within} pools by a within-record pair, {n - within} by cross-record only", flush=True)
    print(f"time k={k} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


def within_set(lengths, s, B):
    """Within-record non-s-family differences l_e + s*beta, beta in B + B (beta = 0 gives l_e)."""
    return {l + s * (b1 + b2) for l in lengths for b1 in B for b2 in B}


def cross_set(A, lengths, s, B, Rr, offs):
    """Cross-record differences of a region with block indices A (records e != e2)."""
    tau = [[offs - s * b for b in B] + [offs + l + s * b for b in B] for l in lengths]
    out = set()
    for e in range(10):
        for e2 in range(10):
            if A[e2] > A[e]:
                base = Rr * (A[e2] - A[e])
                out.update(base + y - x for x in tau[e] for y in tau[e2])
    return out


def disj_layout(k):
    """DISJ rule: WR's greedy pools; pool by pool, the least unused prime step > max(S, B_h) whose
    within-record differences avoid U, then a region drawn (draw_region's schedule) whose cross-record
    differences avoid U; U = all pools' ruler lengths + every earlier non-s-family difference.
    Implemented by running density4_steps.restep with a lazy step stream and a patched draw_region."""
    old, T = wr.layout_greedy(nwr.LEVEL, nwr.TABLE, k, nwr.HH, nwr.P)
    B = old[0]["B"]
    U = set()
    for pl in old:
        U |= set(pl["lengths"])
    assert len(U) == 10 * k                      # ruler lengths are disjoint across pools
    used = set()
    cur = {}

    def steps():
        for pl in old:
            q = max(pl["S"], max(B)) + 1
            while not is_prime(q) or q in used or (within_set(pl["lengths"], q, B) - set(pl["lengths"])) & U:
                q += 1
            used.add(q)
            cur["within"] = within_set(pl["lengths"], q, B)
            yield q

    def draw_ns(rng, Rr, offs, lengths, tused):
        s = offs // max(B)
        assert s * max(B) == offs
        Z = 56
        while True:
            for _ in range(20000):
                A = sorted(rng.sample(range(Z), 10))
                if len({a + b for a in A for b in A}) != 55:
                    continue
                X = cross_set(A, lengths, s, B, Rr, offs)
                if X & U or X & cur["within"]:
                    continue
                U.update(X)
                U.update(cur["within"])
                zs.append(Z)
                return A
            Z += 8

    zs = []
    with patch.object(st, "draw_region", draw_ns):
        pools = st.restep(old, steps(), f"density4_nwr_cap_k:disj:{k}")
    assert len(zs) == k
    return old, pools, T, zs


def run_disj(k):
    t0 = time.time()
    old, pools, T, zs = disj_layout(k)
    shifted = cap.translate(pools)
    ns = [nwr.nons_counter(pl) for pl in shifted]
    cnt = Counter()
    for c in ns:
        cnt.update(c.keys())
    assert max(cnt.values()) == 1                # non-s-family difference sets pairwise disjoint
    for pl in shifted:                           # STEPS / B1 prerequisites, as restep asserts
        assert pl["step"] > max(pl["S"], max(pl["B"])) and is_prime(pl["step"])
    assert len({pl["step"] for pl in shifted}) == k
    worst = 0
    for j, pl in enumerate(shifted):             # N(delta) <= 1 on every realizable delta
        for d in nwr.realizable(pl):
            n = cnt.get(d, 0) - (1 if d in ns[j] else 0)
            assert n <= 1
            worst = max(worst, n)
    st_new = cap.translate(st.restep(old, st.new_steps(old), f"density4_nwr_cap_k:steps:{k}"))
    V = wr.thresholds(nwr.LEVEL, nwr.TABLE)[4]
    t = sum(len(pl["pos"]) for pl in pools)
    Mw = host_M(cap.translate(old))[0]
    Ms = host_M(st_new)[0]
    Md = host_M(shifted)[0]
    print(f"disj k={k}: steps S+1={[pl['S'] + 1 for pl in old]}", flush=True)
    print(f"  steps STEPS={[pl['step'] for pl in st_new]}", flush=True)
    print(f"  steps DISJ ={[pl['step'] for pl in shifted]}", flush=True)
    print(f"  Z DISJ={zs}; max A DISJ={[max(pl['A']) for pl in shifted]}", flush=True)
    print(f"  max N={worst} (asserted <= 1 on every realizable delta of every pool)", flush=True)
    for name, M in (("WR+translate", Mw), ("STEPS+translate", Ms), ("DISJ+translate", Md)):
        print(f"  {name}: occupied M={M} M/M_WR={M / Mw:.6f} t/(MV)^(1/3)={t / (M * V) ** (1 / 3):.9f}", flush=True)
    print(f"time disj k={k} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


DISJ_KS = [2, 4, 8, 16, 32]           # k = 64: opt-in "disj 64" (about 9 min), its own log

if __name__ == "__main__":
    t0 = time.time()
    if sys.argv[1:2] == ["disj"]:
        for k in [int(x) for x in sys.argv[2:]] or DISJ_KS:
            run_disj(k)
    elif sys.argv[1:2] == ["measure"]:
        for k in [int(x) for x in sys.argv[2:]] or KS:
            run(k)
    else:
        print("== Part 1: N(delta) in the translated NWR layout (WR greedy, NWR_CAP translate) ==", flush=True)
        for k in KS:
            run(k)
        print("== Part 2: the DISJ rule (pairwise disjoint non-s-family difference sets) ==", flush=True)
        for k in DISJ_KS:
            run_disj(k)
    print(f"time total {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
