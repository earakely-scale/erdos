"""Möbius closed form: cover on M(k,k) (host-independent) and packing on EP4's host. See FRACCOVER5.md.

Cover: FRACCOVER3's check (fraccover3.light_odd_cycles_pruned + the integer three-arm bound of
fraccover3.verify_cover) run on the grid H = M(k,k) alone, with the cycles dealt to worker
processes.  For k <= 9 the parallel statistics are asserted equal to fraccover3.verify_cover.
Packing: fraccover2.verify_packing, unchanged, on ep4.build(k), EP4's explicit induced host
(EP2's router finds no k = 13 host).  Both sides are asserted equal to fraccover4.closed_form(k).

Usage: python3 -IB fraccover5.py [K ...] [--workers N]   (default K = 3 5 7 9 11 13, N = os.cpu_count())
"""
from fractions import Fraction
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path
import os
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ep
import ep2
import fraccover2
import fraccover3
import fraccover4
import ep4

_ADJ = _WEIGHT = _DEN = None


def _cover_chunk(cycles):
    """fraccover3.verify_cover's loop body over a list of cycles; returns (faces, centres, least)."""
    adj, weight, denominator = _ADJ, _WEIGHT, _DEN
    face_count, centre_count, least = 0, 0, None
    for cycle in cycles:
        face_count += 1
        face = set(cycle)
        face_cost = sum(weight[v] for v in face)
        dist = [fraccover2.parity_distances(adj, weight, face, v) for v in cycle]
        for h in adj.keys() - face:
            centre_count += 1
            arms = [(d.get((h, i % 2)), d.get((h, 1 - i % 2))) for i, d in enumerate(dist)]
            for first, second, third in combinations(arms, 3):
                for b in (0, 1):
                    costs = (first[b], second[1 - b], third[b])
                    if None in costs:
                        continue
                    bound = face_cost + sum(costs) - 2 * weight[h]
                    assert bound >= denominator, (cycle, h, costs, bound)
                    if least is None or bound < least:
                        least = bound
    return face_count, centre_count, least


def verify_cover_parallel(adj, weight, denominator, workers):
    global _ADJ, _WEIGHT, _DEN
    limit = (2 * (denominator - 1) + 4 * max(weight)) // 4
    cycles = list(fraccover3.light_odd_cycles_pruned(adj, weight, limit))
    _ADJ, _WEIGHT, _DEN = adj, weight, denominator
    # Longer cycles cost more; deal them round-robin into many small chunks.
    chunks = [cycles[i::8 * workers] for i in range(8 * workers)]
    with get_context("fork").Pool(workers) as pool:
        parts = pool.map(_cover_chunk, chunks, chunksize=1)
    faces = sum(p[0] for p in parts)
    centres = sum(p[1] for p in parts)
    least = min(p[2] for p in parts if p[2] is not None)
    assert faces == len(cycles)
    assert least == denominator
    return limit, faces, centres, least


def cover(k, workers, recheck=False):
    """Cover side on the grid H = M(k,k) alone.  FRACCOVER2 §1 reduces coverage on ANY induced odd
    subdivision of H (odd routes, triangle-free) to w(K) >= D for odd-K4 subdivisions K of H, so this
    part does not depend on the host."""
    weights, denominator = fraccover3.layer_weights(k)
    adj, _, _ = ep2.mobius(k, k)
    weight = [weights[min(v // k, k - 1 - v // k)] for v in range(k * k)]
    result = verify_cover_parallel(adj, weight, denominator, workers)
    if recheck:
        assert result == fraccover3.verify_cover(adj, weight, denominator)
    return weights, denominator, weight, result


def packing_ep4(k, weight, denominator):
    """FRACCOVER2 §2's packing, unchanged, on EP4's explicit host for M(k,k)."""
    masses = fraccover3.family_masses(k)
    adj, idx, _, place, routes, S, Dl, _, _ = ep4.build(k)
    sites, _ = ep4.fast_check(routes, place, S, Dl)
    sums, lengths = sorted(S), sorted(Dl)
    assert set(routes) == {(u, v) for u in adj for v in adj[u] if u < v}
    assert len(set(place.values())) == k * k
    for (u, v), path in routes.items():
        assert (path[0], path[-1]) == (place[u], place[v])
        assert len(path) >= 4 and len(path) % 2 == 0
    hadj = ep.host_adj(sites, sums, lengths)
    assert all(not (hadj[i] & hadj[j]) for i, j in combinations(range(len(sites)), 2) if hadj[i] >> j & 1)
    sizes, support, total, peak = fraccover2.verify_packing(
        k, idx, place, routes, sites, sums, lengths, hadj, weight, denominator, masses)
    return len(sites), masses, sizes, support, total, peak


def check(k, workers, recheck=False, pack=True):
    started = time.time()
    expected = fraccover4.closed_form(k)
    weights, denominator, weight, (limit, faces, centres, least) = cover(k, workers, recheck)
    assert Fraction(sum(weight), denominator) == expected
    print(f"k={k}: closed form {expected} = {float(expected):.6f}")
    print(f"  cover on M({k},{k}): layer weights={weights}, denominator={denominator}, interior weight=0")
    print(f"  face-cost cutoff={limit}, light odd cycles={faces}, cycle/centre pairs={centres}")
    print(f"  least relaxed face + three-arm cost={least}, cover total={expected}"
          + ("  (parallel = fraccover3.verify_cover)" if recheck else ""))
    sys.stdout.flush()
    cover_time = time.time() - started
    if pack:
        n, masses, sizes, support, total, peak = packing_ep4(k, weight, denominator)
        assert total == expected
        print(f"  EP4 host: sites={n}; family sizes={sizes}, family masses=" + ", ".join(map(str, masses)))
        print(f"  certified induced witnesses={support}, maximum site load={peak}, packing total={total}")
        print(f"  tau*_nhp(EP4 host, k={k})={total}")
    sys.stdout.flush()
    print(f"k={k} took {time.time() - started:.1f} s (cover {cover_time:.1f} s, {workers} workers)",
          file=sys.stderr)


if __name__ == "__main__":
    args = sys.argv[1:]
    workers = os.cpu_count() or 1
    if "--workers" in args:
        i = args.index("--workers")
        workers = int(args[i + 1])
        del args[i:i + 2]
    ks = [int(a) for a in args] or [3, 5, 7, 9, 11, 13]
    fraccover3.algebra_check(25)
    for k in ks:
        # Rows k <= 9: the parallel cover is also compared with fraccover3's sequential one.
        check(k, workers, recheck=k <= 9)
