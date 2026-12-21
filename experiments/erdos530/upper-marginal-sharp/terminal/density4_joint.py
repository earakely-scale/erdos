"""Joint initial loads in the ordinary DENSITY4 layout. Run with python3 -IB."""

import math
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_cq as cq
import density4_poisson_gen as poisson
import density4_random as d4
import density4_tail as tail
import density4_twopos as two
import density4_wr as wr
import density4_wrin as wrin

if not __debug__:
    raise RuntimeError("run with assertions enabled")

NREG = 80  # h = 3 throughout
COLUMNS = ("in4w", "in2w2r", "cross_ww+", "cross_ww0", "cross_wr", "cross_rr")


def cross_class(kind, a, b):
    ka, kb = kind[a], kind[b]
    if ka[0] == kb[0] == "wheel":
        return 3 if ka[2] == kb[2] else 2
    return 4 if "wheel" in (ka[0], kb[0]) else 5


def direct_counts(host):
    """Count incidences from actual four-sets, classified by their sites."""
    counts = [Counter() for _ in COLUMNS]
    between = [Counter() for _ in range(3)]
    kind = host["kind"]
    for quad in d4.block_quads(host):
        groups = {}
        for v in quad:
            groups.setdefault(kind[v][1], []).append(v)
        if len(groups) == 1:
            n_wheel = sum(kind[v][0] == "wheel" for v in quad)
            assert n_wheel in (0, 2, 4)
            if n_wheel:
                col = 0 if n_wheel == 4 else 1
                for a, b in combinations(sorted(quad), 2):
                    if "wheel" in (kind[a][0], kind[b][0]):
                        counts[col][a, b] += 1
        else:
            first, second = groups.values()
            for target, partner in ((first, second), (second, first)):
                a, b = sorted(target)
                if "wheel" in (kind[a][0], kind[b][0]):
                    counts[cross_class(kind, *partner)][a, b] += 1
            for u, a in (first, first[::-1]):
                for v, b in (second, second[::-1]):
                    if "wheel" in (kind[u][0], kind[v][0]):
                        n = (kind[a][0] == "wheel") + (kind[b][0] == "wheel")
                        between[n][tuple(sorted((u, v)))] += 1
    return counts, between


def cross_targets(host, direct):
    """Recount cross-pool target loads by incident differences at both endpoints."""
    is_wheel = {v: kind[0] == "wheel" for v, kind in host["kind"].items()}
    incident = []
    for block in host["blocks"]:
        groups = defaultdict(Counter)
        for u, a in combinations(block, 2):
            counts = groups[a-u]
            counts[u, is_wheel[a]] += 1
            counts[a, is_wheel[u]] += 1
        incident.append(groups)
    stats, rejected, best = Counter(), Counter(), {}
    spans = [max(D) for D in host["labels"]]
    for i, j in combinations(range(host["k"]), 2):
        fixed_matches = Counter()
        pred = [Counter() for _ in range(3)]
        for gap in incident[i].keys() & incident[j].keys():
            for (u, wa), n in incident[i][gap].items():
                for (v, wb), m in incident[j][gap].items():
                    if is_wheel[u] or is_wheel[v]:
                        pred[wa+wb][u, v] += n*m
                        # The only foreign matches left by the all-pairs proof
                        # are between a same-row WW pair and a region pair.
                        short_rr = is_wheel[u] and wa and not (is_wheel[v] or wb) and gap <= spans[i]
                        rr_short = is_wheel[v] and wb and not (is_wheel[u] or wa) and gap <= spans[j]
                        if short_rr or rr_short:
                            fixed_matches[u, v] += n*m
        for u in host["blocks"][i]:
            for v in host["blocks"][j]:
                wheel_ends = is_wheel[u] + is_wheel[v]
                if not wheel_ends:
                    continue
                pair = (u, v)
                assert u < v
                parts = tuple(c[pair] for c in pred)
                assert parts == tuple(c[pair] for c in direct)
                load = sum(parts)
                assert fixed_matches[pair] <= (10 if wheel_ends == 1 else 0)
                stats[wheel_ends] += 1
                rejected[wheel_ends] += load >= host["T"]
                if wheel_ends not in best or (-load, pair) < best[wheel_ends][:2]:
                    best[wheel_ends] = (-load, pair, parts)
    pools = math.comb(host["k"], 2)
    wheels = 6*host["w"]
    assert stats[1] == pools * 2*wheels*NREG and stats[2] == pools*wheels**2
    for n, cls in ((1, "WR"), (2, "WW")):
        if n in best:
            neg, pair, parts = best[n]
            print(f"  cross-{cls} n={stats[n]} bad={rejected[n]} max/T={-neg}/{host['T']}"
                  f" pair={pair} complement(rr,wr,ww)={parts}")
    return sum(stats.values())


def difference_tables(host):
    """Four kinds of partner differences in each pool, including multiplicities."""
    tables = []
    for block in host["blocks"]:
        by_kind = [Counter() for _ in range(4)]
        for a, b in combinations(block, 2):
            by_kind[cross_class(host["kind"], a, b) - 2][b-a] += 1
        tables.append(by_kind)
    return tables


def check_donor(pl, rows, region, by_kind):
    """Check the two alternatives after fixing a donor's maximum, including its last row."""
    positive, short, mixed, region_diffs = by_kind
    pos, D = pl["pos"], pl["D"]
    top = pos[-1]
    full_width = pl["slot"] * top + pl["S"]
    assert max(positive, default=0) <= full_width < min(mixed)
    assert max(region_diffs) <= pl["rho"] < min(mixed)
    assert short == Counter({d: pl["w"] for d in d4.diffs(D)})
    assert max(region_diffs.values()) <= 20

    gaps_below_top = wr.diff_counter(pos[:-1])
    below = set(pos[:-1])
    for delta, count in positive.items():
        gap, e = wrin.split(delta, pl["S"])
        assert gap > 0
        mult = 6 if e == 0 else 1
        assert not e or abs(e) in short
        assert count == mult * (gaps_below_top[gap] + (top-gap in below))
    full_mixed = Counter()
    for row in rows:
        one = wr.diff_counter(region, row)
        assert max(one.values()) <= 2 and one.total() == 6*NREG
        full_mixed.update(one)
    assert full_mixed == mixed


def residual_support(k, w, u):
    """Support bound for heavy static differences (foreign short ww and rr)."""
    assert u > 0
    others = k - 1
    nonshort_mass = others * math.comb(NREG, 2)
    cap = others * 20
    if u > cap + w:
        return 0
    all_by_mass = (nonshort_mass + others * 15 * w) // u
    nonshort_heavy = nonshort_mass // u if u <= cap else 0
    return min(all_by_mass, others * 15 + nonshort_heavy)


def ceil_div(a, b):
    return (a + b - 1) // b


@lru_cache(maxsize=None)
def dynamic_p(k, w, t, inv_error, *, include_wr):
    """Integer certificate for the dynamic terms, with or without foreign mixed pairs."""
    N = 6 * k * w * NREG
    A = 2 * (NREG - 1) * (w - 1)
    b = 2
    if k > 1:
        if include_wr:
            A += (k-1) * (12*(w-1)*max(w-1, NREG) + 6*NREG*w)
            b = 12
        else:
            A += 6 * (k-1) * w * (w-1)
            b = 6
    markov = ceil_div(inv_error * N * A, t)
    # e < 11/4. The float proposes a ceiling; the final comparison is integral.
    estimate = math.ceil((11 * A / (4 * t)) * (inv_error * N) ** (b / t))
    x = max(w - 1, min(markov, estimate))
    if x < markov and (4 * t * x) ** t < (11 * A) ** t * (inv_error * N) ** b:
        x += 1
    assert t * x >= inv_error * N * A or (4*t*x) ** t >= (11*A) ** t * (inv_error*N) ** b
    return 1 + x


@lru_cache(maxsize=None)
def mixed_p(k, w, inv_error):
    """Split T between the joint core and the residual; return P, t and u."""
    T = w + 3
    if k == 1:
        return dynamic_p(k, w, T-1, inv_error, include_wr=False), T-1, 1
    N = 6 * k * w * NREG

    assert 4 * inv_error * k <= 2**w

    def requirements(t):
        core = dynamic_p(k, w, t, 2 * inv_error, include_wr=True)
        heavy = residual_support(k, w, T-t)
        return core, w - 1 + 4 * inv_error * N * heavy

    # The analytic thresholds cross once. Check both adjacent integer splits.
    lo, hi = 1, T-1
    while lo < hi:
        mid = (lo + hi) // 2
        a, b = requirements(mid)
        if a > b:
            lo = mid + 1
        else:
            hi = mid
    return min((max(requirements(t)), t, T-t) for t in {max(1, lo-1), lo})


def profiled_p(pools, static):
    """Use the actual fixed region/short-difference supports in the seven designs."""
    k, w = len(pools), pools[0]["w"]
    if k == 1:
        return mixed_p(k, w, 2)
    assert 4*k <= 2**w
    choices = []
    for u in range(1, w+3):
        t = w+3-u
        draw_P = dynamic_p(k, w, t, 4, include_wr=True)
        for pl, by_diff in zip(pools, static):
            heavy = max((d for d, v in by_diff.items() if v >= u and d > pl["rho"]), default=0)
            draw_P = max(draw_P, 2 * ceil_div(heavy - pl["S"], pl["slot"]))
        choices.append((draw_P, t, u))
    return min(choices)


def all_coefficient(k, w):
    """Union coefficient for an extra position equality or difference match."""
    sidon = 3 * (math.comb(w, 4) + math.comb(w, 3))
    two_rows = 36 * math.comb(w, 2)
    partners = math.comb(NREG, 2) + (k-1) * math.comb(6*w + NREG, 2)
    short_vs_mixed = 15 * (k-1) * 6*w*NREG
    mixed_vs_other = 6*w*NREG * (k-1) * (6*w*NREG + math.comb(NREG, 2))
    return k * (sidon + 2 * two_rows * partners + short_vs_mixed + mixed_vs_other)


def replay(L, k, P):
    H = d4.make_host(L, "ordinary", k, 3, P, 1)
    # cq.wrin_pools checks labels, positions and region sites against the seeded host.
    # Count incidences on H throughout: its omega uses the sampled maximum.
    pools = cq.wrin_pools(L, k, P, 1)
    T, w = H["T"], H["w"]
    direct, between = direct_counts(H)
    tables = difference_tables(H)
    counts, bad, best = Counter(), Counter(), {}
    _, t, u = mixed_p(k, w, 2)
    largest_base = 0
    static = []
    for j, pl in enumerate(pools):
        cq.check_hyp(pl)
        pos = set(pl["pos"])
        region = sorted(v for v in H["blocks"][j] if H["kind"][v][0] != "wheel")
        labels = {}
        wheel_by_label = [[] for _ in pl["D"]]
        rows = [row for row in H["rows"] if H["kind"][row[0]][1] == j]
        check_donor(pl, rows, region, tables[j])
        for row in rows:
            p = H["kind"][row[0]][2]
            for i, v in enumerate(row):
                labels[v] = (p, i)
                wheel_by_label[i].append((p, v))
        D = pl["D"]
        cross = [Counter() for _ in range(4)]
        for i, by_kind in enumerate(tables):
            if i != j:
                for dest, src in zip(cross, by_kind):
                    dest.update(src)
        residual = cross[1] + cross[3]
        static.append(residual)
        freq = Counter(residual.values())
        for level in range(1, max(freq, default=0) + 2):
            assert sum(n for v, n in freq.items() if v >= level) <= residual_support(k, w, level)
        base = {d: w-1 + tables[j][3][d] + cross[3][d] for d in d4.diffs(D)}
        largest_base = max(largest_base, max(base.values()))

        def check(cls, a, b, within_ww, within_mixed):
            pair = (a, b)
            assert a < b
            delta = b-a
            parts = (within_ww, within_mixed, *(c[delta] for c in cross))
            assert parts == tuple(c[pair] for c in direct), (L, k, P, pair, parts)
            load = sum(parts)
            counts[cls] += 1
            bad[cls] += load >= T
            if cls not in best or (-load, pair) < best[cls][:2]:
                best[cls] = (-load, pair, parts)
            return parts

        for r in region:
            for i in range(len(D)):
                F, offsets = wrin.formula(region, D, 0, i, r)
                assert F <= 1 and max(offsets.values(), default=0) <= 2
                # Offsets are relative to the sampled wheel position.
                for p, x in wheel_by_label[i]:
                    Y = sum(c for off, c in offsets.items() if p+off in pos)
                    parts = check("WR", r, x, 0, F+Y)
                    Z, V, R = parts[2], parts[4], residual[x-r]
                    assert R == parts[3] + parts[5]
                    assert x-r > max(pl["rho"], pl["slot"] * max(pos) + pl["S"])
                    assert sum(parts) <= 1 + Y + Z + V + R
                    assert sum(parts) < T or Y + Z + V >= t or R >= u

        comp = {}
        sidon = cq.sidon_doubles(pos)
        for a, b in combinations(sorted(labels), 2):
            p, i = labels[a]
            q, other_label = labels[b]
            if p == q:
                centred = sum(2*p-v in pos for v in pos if v < p)
                wheel = w-1 + 2*centred
                cls = "same"
            else:
                if (p, q) not in comp:
                    comp[p, q] = two.components(pos, p, q)
                wheel = two.formula_in(i == other_label, comp[p, q])
                cls = "two"
            parts = check(cls, a, b, wheel, tables[j][3][b-a])
            if p == q:
                assert parts[3] == 0
                assert sum(parts) == base[b-a] + 2*centred + parts[2] + parts[4]
                assert not sidon or centred == 0
                assert sum(parts) < T or not sidon or base[b-a] >= T or parts[2] or parts[4]
            else:
                assert not sidon or wheel == (5 if i == other_label else 1)
                assert sum(parts) < T or not sidon or any(parts[1:])

    assert counts == {"WR": 6*k*w*NREG, "same": 15*k*w, "two": 36*k*math.comb(w, 2)}
    certified, pt, pu = profiled_p(pools, static)
    print(f"L={L} k={k} P={P} T={T} seed=1 static_max={largest_base} clearance={largest_base<T}"
          f" profile_P={certified} t={pt} u={pu}")
    for cls in ("WR", "same", "two"):
        neg, pair, parts = best[cls]
        print(f"  {cls:4} n={counts[cls]} bad={bad[cls]} max/T={-neg}/{T} pair={pair} split={parts}")
    return sum(counts.values()), cross_targets(H, between)


def static_example():
    # Two lawful rulers with a label gap equal to another pool's helper gap.
    rulers = [[0, 1, 4, 10, 12, 17], [198*i for i in (0, 1, 4, 10, 12, 17)]]
    rng, used, target_used = Random(530), set(), set()
    pl = [wr.make_pool_fixed(rng, 36, 3, 576, D[-1], used, target_used, D) for D in rulers]
    for pool in pl:
        cq.check_hyp(pool)
        assert cq.sidon_doubles(pool["D"])
    d = rulers[1][1]
    rr = wr.diff_counter(pl[0]["region"])[d]
    assert d == pl[0]["step"] * pl[0]["B"][1] and rr == 20
    print(f"Fixed obstruction: D0={rulers[0]} D1={rulers[1]} delta={d} foreign_rr={rr}"
          f" load>=w-1+{rr}=52 at T=36 for every draw")
    for k in (1, 2, 4, 8, 64):
        safe = [[(100*k+j)*d for d in rulers[0]] for j in range(k)]
        assert all(cq.sidon_doubles(D) for D in safe)
        assert len(set.union(*(d4.diffs(D) for D in safe))) == 15*k
        assert max(D[-1] for D in safe) < 10*(safe[0][-1]+1)
    print("Scaled rulers: disjoint differences and short-gap clearance checked for k=1,2,4,8,64.")



def table():
    # The two source papers have different 24-row grids. Print their union.
    wr_grid = {(L, k) for L in (6, 8, 10, 16, 32, 64) for k in (1, 2, 4, 8)}
    tail_grid = {(L, k) for L in (4, 6, 8, 10, 16, 32) for k in (2, 4, 8, 64)}
    print("L k grid | P_Y P_Z P_core P_WR t u P_all | P/T in the same order (t,u omitted)")
    for L, k in sorted(wr_grid | tail_grid):
        T, w, theta = L*L, L*L-3, L*L//2
        py = wrin.least_P(T, 3, k, theta, cmax=2)
        H = 6*(k-1)
        if H:
            pm = ceil_div(36*k*w*w * w*(w-1)*H, theta)
            pz = max(w, min(pm, poisson.chernoff_ceiling(k, w, theta, H, 6)))
            # TAIL Lemma 2, evaluated at the corresponding older c=12 threshold.
            old = max(w, poisson.chernoff_ceiling(k, w, theta, H, 12))
            mu = w*(w-1)*H / old
            assert mu <= theta and 18*k*w*w * tail.tail_bound(mu/6, theta/6) <= 0.5
        else:
            pz = w
        core = dynamic_p(k, w, T-1, 2, include_wr=False)
        mixed, t, u = mixed_p(k, w, 2)
        all_pairs = w-1 + 2*all_coefficient(k, w)
        grid = ("W" if (L, k) in wr_grid else "") + ("T" if (L, k) in tail_grid else "")
        print(f"{L} {k} {grid} | {py} {pz} {core} {mixed} {t} {u} {all_pairs} | "
              + " ".join(f"{v/T:.5g}" for v in (py, pz, core, mixed, all_pairs)))


def main():
    print("Original WRIN hosts; columns " + " ".join(COLUMNS))
    totals = [replay(*row) for row in cq.WRIN_ROWS]
    inside, between = map(sum, zip(*totals))
    print(f"All {inside} within-pool and {between} cross-pool target pairs agree with the four-set"
          " index, including absent incidences.")
    static_example()
    table()


if __name__ == "__main__":
    main()
