"""Row induction for the Mobius cover inequality on rectangular hosts M(h,k). See FRACCOVER7.md.

L(h,k): for odd 3 <= h <= k, every odd-K4 subdivision K of M(h,k) (h rows, k columns, closures
(r,k-1)(h-1-r,0)) has sum_{v in K} w_{d(v)} >= D(h,k), where d(r,c) = min(r, h-1-r), n = (h-1)/2,
w_d = (k-2)^(n-1-d) k^d (d < n), w_n = w_(n-1), D(h,k) = (2k+2) k^(n-1).  L(k,k) is FRACCOVER5 §3.

This script checks, in exact integer arithmetic:
  1. Lemma A's bookkeeping: rows 1..h-2 of M(h,k) induce M(h-2,k) and w^(h) = k w^(h-2) there,
     D(h,k) = k D(h-2,k)  (odd 5 <= h <= k <= 25);
  2. Lemma B's fact (B1) on every odd cycle of M(3,k), odd k <= 9: it crosses every column gap an
     odd number of times (also asserted on every light odd cycle of item 3); L(3,k) itself (least
     bound 2k+2) is in item 3;
  3. L(h,k) for every odd 3 <= h <= k <= 13, by FRACCOVER3's relaxed face + three-arm bound
     (fraccover5._cover_chunk, unchanged) on one face per orbit of the order-4k group of M(h,k),
     enumerated as in fraccover6 (its helpers, unchanged).  For h = k the rows are asserted equal
     to FRACCOVER3-6's logged rows; for k <= 9 the orbit union equals the plain
     fraccover3.light_odd_cycles_pruned output and the statistics equal fraccover3.verify_cover.
The case h = k = 13 is FRACCOVER6's row (47 s); it is rerun here.

Usage: python3 -IB fraccover7.py [--workers N]   (timings to stderr; stdout is deterministic)
"""
from multiprocessing import get_context
from pathlib import Path
import os
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ep2
import fraccover3
import fraccover5
import fraccover6

KMAX = 13


def weights(h, k):
    n = h // 2
    w = [(k - 2) ** (n - 1 - d) * k ** d for d in range(n)]
    return w + [w[-1]], (2 * k + 2) * k ** (n - 1)


def host(h, k):
    adj, _, _ = ep2.mobius(h, k)
    w, den = weights(h, k)
    layer = [min(v // k, h - 1 - v // k) for v in range(h * k)]
    return adj, [w[d] for d in layer], layer, den


def group(h, k):
    """Strip shift s (order 2k; s^k is the row flip r -> h-1-r) and column reversal t."""
    def s(v):
        r, c = divmod(v, k)
        return r * k + c + 1 if c < k - 1 else (h - 1 - r) * k
    shift = [s(v) for v in range(h * k)]
    rev = [(v // k) * k + (k - 1 - v % k) for v in range(h * k)]
    maps, g = [], list(range(h * k))
    for _ in range(2 * k):
        maps.append(g)
        maps.append([rev[x] for x in g])
        g = [shift[x] for x in g]
    assert g == list(range(h * k)) and len({tuple(x) for x in maps}) == 4 * k
    return maps


def lemma_a_bookkeeping(kmax=25):
    for k in range(5, kmax + 1, 2):
        for h in range(5, k + 1, 2):
            big, wb, _, db = host(h, k)
            small, ws, _, ds = host(h - 2, k)
            inner = {v for v in big if 1 <= v // k <= h - 2}
            lift = {u: u + k for u in small}            # (r,c) -> (r+1,c)
            assert set(lift.values()) == inner
            for u in small:
                assert {lift[x] for x in small[u]} == big[lift[u]] & inner
                assert wb[lift[u]] == k * ws[u]
            assert db == k * ds
    print(f"Lemma A bookkeeping: rows 1..h-2 of M(h,k) induce M(h-2,k), w^(h) = k*w^(h-2) there and "
          f"D(h,k) = k*D(h-2,k), for odd 5 <= h <= k <= {kmax}")


def gap_crossings(cycle, k):
    """Number of edges of the cycle between columns c and c+1 (c = k-1: the closures), per c."""
    out = [0] * k
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        ca, cb = a % k, b % k
        if ca == cb:
            continue
        lo = min(ca, cb) if abs(ca - cb) == 1 else k - 1
        out[lo] += 1
    return out


def lemma_b_facts():
    for k in range(3, 10, 2):
        adj, wt, _, den = host(3, k)
        assert den == 2 * k + 2 and set(wt) == {1}
        n = 0
        # Cost limit 3k = |V|: this is every odd cycle of M(3,k).
        for cyc in fraccover3.light_odd_cycles_pruned(adj, wt, 3 * k):
            n += 1
            assert all(x % 2 == 1 for x in gap_crossings(list(cyc), k))
        print(f"Lemma B fact (B1), k={k}: all {n} odd cycles of M(3,{k}) cross every column gap an odd number of times")


def orbit_reps(h, k, adj, weight, layer, limit, workers, depth=6):
    """fraccover6.orbit_reps for M(h,k): every light odd cycle through (d,0) inside layers >= d."""
    maps = group(h, k)
    backs = [fraccover6._pruning(adj, weight, layer, d * k, limit) for d in range(h // 2 + 1)]
    tasks = []
    for d in range(h // 2 + 1):
        for item in fraccover6.prefixes(adj, weight, backs[d], d * k, limit, depth):
            tasks.append((d, item[0], item[1], len(item) == 3))
    fraccover6._CTX = (adj, weight, layer, maps, backs, limit)
    fraccover6._DEPTH = depth
    reps = {}
    with get_context("fork").Pool(workers) as pool:
        for part in pool.imap_unordered(fraccover6._reps_compute, tasks, chunksize=1):
            for c, size in part.items():
                assert reps.setdefault(c, size) == size
    return reps, maps


def check(h, k, workers):
    started = time.time()
    adj, weight, layer, den = host(h, k)
    limit = (2 * (den - 1) + 4 * max(weight)) // 4
    reps, maps = orbit_reps(h, k, adj, weight, layer, limit, workers)
    assert all(x % 2 == 1 for c in reps for x in gap_crossings(list(c), k))
    faces = sum(reps.values())
    pairs = sum(size * (h * k - len(c)) for c, size in reps.items())
    fraccover5._ADJ, fraccover5._WEIGHT, fraccover5._DEN = adj, weight, den
    rep_list = sorted(reps, key=len)
    chunks = [rep_list[i::8 * workers] for i in range(8 * workers)]
    with get_context("fork").Pool(workers) as pool:
        parts = pool.map(fraccover5._cover_chunk, chunks, chunksize=1)
    assert sum(p[0] for p in parts) == len(reps)
    least = min(p[2] for p in parts if p[2] is not None)
    assert least == den
    note = ""
    if k <= 9:
        full = {fraccover6.normalise(tuple(g[v] for v in c)) for c in reps for g in maps}
        assert full == set(fraccover3.light_odd_cycles_pruned(adj, weight, limit))
        assert fraccover3.verify_cover(adj, weight, den) == (limit, faces, pairs, least)
        note += " (= fraccover3 enumeration and verify_cover)"
    if h == k:
        assert (limit, faces, pairs) == fraccover6.LOGGED[k]
        note += " (= FRACCOVER3-6 log)"
    print(f"h={h}, k={k}: D={den}, cutoff={limit}, light odd cycles={faces} in {len(reps)} orbits, "
          f"pairs={pairs}, least bound={least} = D{note}")
    sys.stdout.flush()
    print(f"h={h} k={k} took {time.time() - started:.1f} s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    args = sys.argv[1:]
    workers = os.cpu_count() or 1
    if "--workers" in args:
        i = args.index("--workers")
        workers = int(args[i + 1])
        del args[i:i + 2]
    t0 = time.time()
    lemma_a_bookkeeping()
    lemma_b_facts()
    for k in range(3, KMAX + 1, 2):
        for h in range(3, k + 1, 2):
            check(h, k, workers)
    print("L(h,k) holds with least bound exactly D(h,k) for every odd 3 <= h <= k <= 13")
    print(f"total {time.time() - t0:.1f} s", file=sys.stderr)
