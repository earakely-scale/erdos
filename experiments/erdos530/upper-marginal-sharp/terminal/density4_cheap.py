#!/usr/bin/env python3
"""Cheap slots for the h6 test. Run python3 -IB density4_cheap.py [L k]."""
from functools import lru_cache
from itertools import accumulate
from math import comb
from pathlib import Path
from random import Random
import re
import sys
from unittest.mock import patch

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import density4_random as random_layout

RANDOM_HOST = random_layout.make_host  # save before NOH6 installs its layout
import density4_noh6 as noh6


def original_pools(level, table, k, h, P, seed):
    T = random_layout.thresholds(level, table)[3]
    rng = Random(f"density4:{level}:{table}:{k}:{h}:{P}:{seed}")
    used, target = set(), set()
    return [random_layout.make_pool(rng, T, h, P, 31, used, target) for _ in range(k)]


def signed_differences(D):
    return {x - y for x in D for y in D}


def slot_rule(labels, w, P, separating_min):
    """Minimize the largest slot among the sufficient choices in the note."""
    k = len(labels)
    span = max(D[-1] for D in labels)
    Es = [signed_differences(D) for D in labels]
    best = None
    for c in range(1, span + 2):
        divided = [{e // c for e in E if e % c == 0} for E in Es]
        size = max(map(len, divided))
        base = max(2, w, (2 * span + c) // c)
        if size == 1:
            base = max(base, separating_min)
        else:
            A = (k - 1) * (w - 1) * size
            if A >= P:
                continue
            if A:
                quotient = (P - 1) // A
                base = max(base, (P + quotient - 1) // quotient)
        primes = noh6.primes_from(base, k)
        candidate = (c * primes[-1], c, primes, divided)
        if best is None or candidate[0] < best[0]:
            best = candidate
        if size == 1:
            break
    _, c, primes, divided = best
    return c, primes, divided


def choose_positions(rng, P, w, j, primes, divided):
    # p is ruled out by an earlier x precisely when p-x is in one of these residue sets.
    restrictions = []
    for i, q in enumerate(primes):
        if i != j:
            inverse = pow(primes[j], -1, q)
            restrictions.append((q, {(-e * inverse) % q for e in divided}, set()))
    chosen = []
    for p in rng.sample(range(P), P):
        if all(p % q not in blocked for q, _, blocked in restrictions):
            chosen.append(p)
            if len(chosen) == w:
                return sorted(chosen)
            for q, offsets, blocked in restrictions:
                blocked.update((p + d) % q for d in offsets)
    assert divided == {0}  # the counting guarantee prevents a greedy dead end otherwise
    return None


def verify_sites(labels, slots, positions, w, P):
    assert len(labels) == len(slots) == len(positions) >= 2
    for j, (D, s, pos) in enumerate(zip(labels, slots, positions)):
        assert s >= 2 * max(D) + 1 and len(pos) == len(set(pos)) == w
        assert 0 <= min(pos) and max(pos) < P
        sites = [s * p + d for p in pos for d in D]
        for i, q in enumerate(slots):
            if i != j:
                assert len({v % q for v in sites}) == 6 * w


def make_host(level, table, k, h, P, seed):
    orig = original_pools(level, table, k, h, P, seed)
    labels = [pl["D"] for pl in orig]
    w = len(orig[0]["pos"])
    rng = Random(f"cheap:{level}:{table}:{k}:{h}:{P}:{seed}")
    for separating_min in (w, 2 * w):
        c, primes, divided = slot_rule(labels, w, P, separating_min)
        positions = [choose_positions(rng, P, w, j, primes, E) for j, E in enumerate(divided)]
        if all(pos is not None for pos in positions):
            break
    else:
        assert all(E == {0} for E in divided)
        positions = [list(range(w)) if pos is None else pos for pos in positions]
    slots = [c * q for q in primes]
    H = assemble_wheels(orig, slots, positions, level, table, h, P, seed)
    H["cheap"] = c, max(map(len, divided))
    return H


def assemble_wheels(orig, slots, positions, level, table, h, P, seed):
    k = len(orig)
    verify_sites([pl["D"] for pl in orig], slots, positions, len(orig[0]["pos"]), P)
    pools = [noh6.rebuild_wheel(pl, s, pos) for pl, s, pos in zip(orig, slots, positions)]
    with patch.object(random_layout, "make_pool", side_effect=pools) as draw:
        H = RANDOM_HOST(level, table, k, h, P, seed)
        assert draw.call_count == k
    H["noh6"] = dict(slots=slots, pos=positions)  # read by noh6.pools_of
    return H


def check_host_pairs(H):
    pools = noh6.pools_of(H)
    count = 0
    for j in range(H["k"]):
        tally, _ = noh6.d4h.pair_stats(pools, j)
        assert all(h6 == 0 for _h1, h6, _same_position in tally)
        count += sum(tally.values())
    assert count == H["k"] * comb(6 * H["w"], 2)
    return count


def cyclic_minimum(D, w):
    """Least circumference for w disjoint translates of D (here used on a 28-site span)."""
    S = max(D)
    forbidden = sum(1 << e for e in signed_differences(D) if e > 0)
    window = (1 << S) - 1

    @lru_cache(None)
    def moves(state):
        # Bit b marks a start b behind the latest one. All gaps >= S+1 reset to {0}.
        return [(g, 1 | ((state << g) & window)) for g in range(1, S + 2)
                if not ((state << g) & forbidden)]

    states = {1}
    todo = [1]
    while todo:
        for _, nxt in moves(todo.pop()):
            if nxt not in states:
                states.add(nxt)
                todo.append(nxt)
    least = w * (S + 1)
    for start in states:
        cost = {start: 0}
        for _ in range(w):
            later = {}
            for state, total in cost.items():
                for g, nxt in moves(state):
                    if total + g < later.get(nxt, least + 1):
                        later[nxt] = total + g
            cost = later
        least = min(least, cost.get(start, least))
    return least, len(states)


# Fixed-P upper certificates. Entries are positions, in pool order.
POS2 = [
    [
        6, 17, 42, 59, 82, 93, 152, 194, 200, 363, 639, 732, 985, 1106, 1399, 1570, 1933,
        1981, 2226, 2395, 2631, 2817, 2870, 3146, 3672, 3754, 3914, 4052, 4136, 4446, 4474,
        4480, 4575,
    ],
    [
        16, 125, 133, 186, 190, 214, 311, 315, 566, 958, 1314, 1399, 1767, 1965, 2159, 2252,
        2713, 2891, 3008, 3109, 3182, 3291, 3627, 3853, 4011, 4023, 4100, 4116, 4213, 4282,
        4488, 4573, 4593,
    ],
]
POS4 = [
    [
        0, 331, 349, 518, 1018, 1115, 1540, 2056, 2199, 2274, 2604, 2675, 2971, 3017, 3034,
        3333, 3439, 3714, 4003, 4718, 4767, 4919, 5131, 5148, 5639, 5657, 6405, 7358, 7538,
        7658, 8616, 9027, 9142,
    ],
    [
        169, 213, 772, 892, 1321, 1472, 1652, 2284, 2376, 2484, 2527, 2586, 3606, 3783, 3898,
        4023, 4707, 5441, 6058, 6060, 6321, 6511, 7373, 7697, 7746, 7770, 8166, 8623, 8723,
        8860, 8884, 9030, 9089,
    ],
    [
        267, 309, 1013, 1045, 1177, 1665, 1811, 1966, 2053, 2061, 2748, 2903, 2962, 3055,
        3165, 3597, 3881, 3946, 4395, 4467, 4991, 5094, 5708, 5803, 6019, 6031, 6579, 6797,
        7325, 7686, 8361, 8804, 8929,
    ],
    [
        377, 1116, 1354, 1893, 1946, 1992, 2434, 2663, 2762, 2856, 2951, 2997, 3111, 3686,
        3892, 4023, 4065, 4626, 4693, 5660, 5706, 6260, 6432, 7540, 7550, 7634, 7645, 7664,
        7992, 8094, 8211, 8391, 8829,
    ],
]


def fixed_minima(reference):
    for k in (2, 4):
        P = reference[6, k]["P"]
        pools = original_pools(6, "ordinary", k, 3, P, 1)
        labels = [pl["D"] for pl in pools]
        w = len(pools[0]["pos"])
        if k == 2:
            slots = [279, 287]
            gaps = [1, 14, 5, 14] * 7 + [1, 14, 5, 15, 14]
            starts0 = list(accumulate([0] + gaps[:-1]))
            starts1 = [r + t for t in (0, 93, 186)
                       for r in (0, 3, 6, 9, 32, 35, 38, 41, 64, 67, 70)]
            positions = POS2
            for s, q, starts, pos in zip(slots, reversed(slots), [starts0, starts1], positions):
                assert sorted(s * p % q for p in pos) == sorted(starts)
            lower, count = cyclic_minimum(labels[0], w)
            assert (lower, count) == (287, 51) and sum(gaps) == lower
            reason = f"minimum closed walk over {count} states for pool 0"
        else:
            slots = [392, 393, 394, 395]
            positions = POS4
            lower = max(2 * max(D) + 1 for D in labels)
            reason = "slot spacing of pool 3"
        H = assemble_wheels(pools, slots, positions, 6, "ordinary", 3, P, 1)
        n = check_host_pairs(H)
        assert lower == max(slots) and w == 33
        print(f"OPTIMUM L=6 k={k} P={P} w={w} Smax={max(map(max, labels))} rulers={labels}")
        print(f"  slots={slots} max={lower} lower certificate={reason}; h6=0 on {n} pairs")

        # Run RANDOM's search with its grid restricted to this one certified witness.
        exponent = (P // H["T"]).bit_length() - 1
        assert P == H["T"] << exponent
        with (patch.object(random_layout, "make_host", return_value=H),
              patch.object(random_layout, "HH_GRID", (3,)),
              patch.object(random_layout, "P_FIRST", exponent),
              patch.object(random_layout, "P_LAST", exponent + 1)):
            ratio = random_layout.replay(6, "ordinary", k)
        print(f"  OPTIMUM REPLAY k={k}: M={max(H['host'])} ratio={ratio:.4f}", flush=True)


def logged_noh6():
    out = {}
    for line in (HERE / "density4_noh6.log").read_text().splitlines():
        if line.startswith("  COMPARE"):
            m = re.search(r"L=(\d+) k=(\d+): P=(\d+) .*?M=(\d+) .*?ratio=([.\d]+)", line)
            out[int(m[1]), int(m[2])] = int(m[3]), int(m[4]), float(m[5])
    return out


def main():
    reference = noh6.logged_random()
    baseline = logged_noh6()
    fixed_minima(reference)
    for L, k in noh6.ROWS:
        with patch.object(random_layout, "make_host", make_host):
            ratio = random_layout.replay(L, "ordinary", k)
        H = noh6.LAST["H"]
        count = check_host_pairs(H)
        M = max(H["host"])
        c, size = H["cheap"]
        rr = reference[L, k]
        P0, M0, r0 = baseline[L, k]
        print(f"CHEAP L={L} k={k} c={c} max_divided_size={size} slots={H['noh6']['slots']} "
              f"h6=0 on {count} pairs")
        print(f"  P,M,ratio  cheap=({H['P']},{M},{ratio:.4f}) "
              f"NOH6=({P0},{M0},{r0:.4f}) RANDOM=({rr['P']},{rr['M']},{rr['ratio']:.4f})",
              flush=True)


if __name__ == "__main__":
    main()
