"""Exact replays for REACH.md. Run with python3 -IB reach.py."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
import fastrefine
from chain import first_reduction
from reach_fastrefine import refine, thresholds
from refine_sim import greedy_sidon
from sidon import bose_chowla, is_sidon


CORE = (15, -13, 1, 5, -5, -7, -9, 3, -3)
RECORD_PAIRS = ((7, 11), (0, 2))
FIBRES = ((0,), (1,), (6,), (4, 5), (8,), (2, 3), (7,))
L = 5
M = L**16
PRIME = 1009


def coordinate(x):
    return 128 * 32 * PRIME**2 - x


def make_host(pair_cutoff):
    """The S1 host from swarm entry 49928 with the specified helper count."""
    raw = set(CORE).union(*RECORD_PAIRS)
    i = 0
    for a, b in RECORD_PAIRS:
        for _ in range((pair_cutoff + 1) // 2):
            for by_difference in (True, False):
                i += 1
                x = 128 * (10 * PRIME**2 + 2 * PRIME * i + i**2 % PRIME)
                partner = x + b - a if by_difference else a + b - x
                raw.update((x, partner))
    sites = sorted({coordinate(x) for x in raw} | {1, M})
    assert len(sites) == 15 + 2*i and sites[0] == 1 and sites[-1] == M
    return sites


def initial_loads(sites):
    """Count incidences from pair sums and differences, independently of refine."""
    sites = set(sites)
    sums, diffs = Counter(), Counter()
    for a, b in combinations(sorted(sites), 2):
        sums[a+b] += 1
        diffs[b-a] += 1
    vertex_totals = Counter()
    peak = 0
    for a, b in combinations(sorted(sites), 2):
        d = b-a
        count = sums[a+b] + diffs[d] - 2 - (a-d in sites) - (b+d in sites)
        assert count >= 0
        peak = max(peak, count)
        vertex_totals[a] += count
        vertex_totals[b] += count
    assert all(count % 3 == 0 for count in vertex_totals.values())
    total = sum(vertex_totals.values())
    quads, remainder = divmod(total, 12)
    assert remainder == 0
    progressions = sum(sums[2*x] for x in sites)
    assert sum(comb(k, 2) for k in diffs.values()) == 2*quads + progressions
    return quads, peak, max(vertex_totals.values(), default=0) // 3


def validate():
    rng = Random(530)
    runs = 0
    for _ in range(6):
        sites = sorted(rng.sample(range(1, 81), rng.randint(22, 32)))
        quads, _, _ = initial_loads(sites)
        for target in ([], greedy_sidon(sites, rng)):
            assert is_sidon(target)
            for level in (2, 3, 5):
                reference = fastrefine.refine(sites, target, level)
                assert refine(sites, target, level, table="ordinary") == reference
                assert reference[-1] == quads
                runs += 1
    assert initial_loads([0, 1, 2]) == (0, 0, 0)
    assert initial_loads([0, 1, 2, 3]) == (1, 1, 1)
    print(f"ordinary differential: {runs} runs, identical ordered F, U, E, adjacency, origins, steps and four-set count")


def check_s1(core, adj):
    """Compare the actual component with the clique blow-up of C7 and separate its polytopes."""
    point = {}
    for i, fibre in enumerate(FIBRES):
        neighbours = FIBRES[i-1] + fibre + FIBRES[(i+1) % len(FIBRES)]
        for j in fibre:
            v = core[j]
            assert adj[v] == {core[k] for k in neighbours if k != j}
            point[v] = Fraction(1, 2*len(fibre))
    value, alpha = census.check_point(core, adj, point, dict.fromkeys(core, 1))
    assert (value, alpha) == (Fraction(7, 2), 3)
    return value, alpha


def replay_host(table):
    cutoff = thresholds(L, table)[3]
    sites = make_host(cutoff)
    pairs = [tuple(sorted(map(coordinate, p))) for p in RECORD_PAIRS]
    target = {v for p in pairs for v in p}
    assert is_sidon(target)
    quads, pair_load, vertex_load = initial_loads(sites)
    print(f"{table} host: M={M} n={len(sites)} four-sets={quads} max pair={pair_load} max vertex={vertex_load}")
    containers = {}
    for outer in ("ordinary", "final"):
        level = L**2
        _, _, _, pair_limit, vertex_limit = thresholds(level, outer)
        assert pair_load < pair_limit and vertex_load < vertex_limit
        live, _, fixed, edges, _, steps, nq = refine(sites, target, level, table=outer)
        assert not fixed and not edges and live == set(sites) and steps == 1 and nq == quads
        containers[outer] = set(fixed) | live
        print(f"  outer {outer} L1={level} cutoffs={pair_limit}/{vertex_limit} queries=0 C2=C1")
    c2 = containers[table]
    live, adj, fixed, edges, origin, steps, nq = refine(sorted(c2), target, L, table=table)
    assert fixed == [v for p in pairs for v in p] and steps == 3 and nq == quads
    expected_origins = {('4yes', p) for p in pairs}
    assert live == c2 - target and set(origin) == edges and set(origin.values()) == expected_origins
    loads = [sum(origin[e] == ('4yes', p) for e in edges) for p in pairs]
    assert loads == ([32, 33] if table == "ordinary" else [406, 407])
    core = tuple(map(coordinate, CORE))
    core_edges = {e for e in edges if not e.isdisjoint(core)}
    assert [sum(origin[e] == ('4yes', p) for e in core_edges) for p in pairs] == [6, 7]
    value, alpha = check_s1(core, adj)
    print(f"  last stage ({table}, L={L}): rule 4 Yes on {RECORD_PAIRS}, inserted={loads}, |E|={len(edges)}")
    print(f"  isolated S1: {len(core_edges)} edges, origins=6+7, feasible marginal sum={value}, alpha={alpha}")


def plant_small():
    ambient = 128
    h = 9
    assert (h-1)**16 < ambient**7 <= h**16
    target = [3, 18, 30, 43, 46, 65, 98, 102, 107, 109]
    core = {109-x for x in CORE}
    record = {109-x for p in RECORD_PAIRS for x in p}
    assert is_sidon(target) and core.isdisjoint(target)
    c1, sample, recorded = first_reduction(ambient, target, h, Random(3))
    assert sample == sorted(set(target) - {18}) and not recorded
    rem = set(c1) - set(sample) - set(recorded)
    assert core <= rem and record <= set(sample)
    print(f"planted interval: M={ambient} h={h} sample={sample} |C1|={len(c1)} |remainder|={len(rem)}")
    print(f"  first queries={ambient-len(c1)} (all No), S1 core in remainder={len(core)}, record sites in T={len(record)}")
    assert 1 < ambient <= 2**8 and ambient <= 2**16
    u, _, f, _, _, _, _ = refine(c1, target, 2, table="ordinary")
    c2 = set(f) | u
    assert len(c2 & core) == 4 and record <= c2
    print(f"  ordinary outer L1=2: |C2|={len(c2)}, S1 core retained={len(c2 & core)}/9")
    for table, expected in (("ordinary", (13, 1, 3)), ("final", (18, 0, 4))):
        u, _, _, edges, _, _, _ = refine(sorted(c2), target, 2, table=table)
        assert (len(u), len(edges), len(u & core)) == expected
        print(f"  last stage ({table}, L=2): |U|={len(u)} |E|={len(edges)} S1 core live={len(u & core)}/9")


def local_suffix(n, sample, period):
    """Last h vertices in the isolated blank class's least-max-degree deletion order."""
    differences = sorted({(b-a)//period for a, b in combinations(sorted(sample), 2)})
    degrees = [bisect_right(differences, j) + bisect_right(differences, n-1-j) for j in range(n)]
    for _ in range(n-len(sample)):
        j = degrees.index(max(degrees))
        degrees[j] = -1
        for d in differences:
            if j >= d and degrees[j-d] >= 0:
                degrees[j-d] -= 1
            if j+d < n and degrees[j+d] >= 0:
                degrees[j+d] -= 1
    return [j for j, degree in enumerate(degrees) if degree >= 0]


def residue_replay():
    base, n = bose_chowla(59)
    ambient, h = 3*n, 58
    assert (h-1)**16 < ambient**7 <= h**16
    target = sorted(3*(v+1) for v in base)
    c1, sample, recorded = first_reduction(ambient, target, h, Random(530))
    rem = set(c1) - set(sample) - set(recorded)
    guaranteed = local_suffix(n, sample, 3)
    common = {j for j in range(n) if 3*j+1 in rem and 3*j+2 in rem}
    assert len(guaranteed) == h and set(guaranteed) <= common
    a = 3*guaranteed[0]+1
    enlarged = sorted(target + [a])
    assert is_sidon(enlarged)
    seed = 633
    assert first_reduction(ambient, enlarged, h, Random(seed)) == (c1, sample, recorded)
    sites, b = set(c1), a+1
    sum_mates = sum(x < a+b-x and a+b-x in sites for x in sites)
    adjacent_pairs = sum(x+1 in sites for x in sites)
    load = sum_mates + adjacent_pairs - 2 - (a-1 in sites) - (b+1 in sites)
    assert load >= len(common)-1
    assert 3**8 < ambient <= 4**8 and load >= thresholds(4, "final")[3]
    print(f"residue replay: M={ambient} h={h} first records={len(recorded)} |C1|={len(c1)}")
    print(f"  forced rows={h}, actual common rows={len(common)}, marked site={a}, augmented sample seed={seed}")
    print(f"  same T, ordered records and remainder. Pair {(a,b)} has load={load} (outer cutoffs 16/256)")
    live, _, fixed, _, _, steps, nq = refine(c1, enlarged, 4)
    c2 = set(fixed) | live
    assert (nq, steps-1, len(fixed), len(live)) == (5411024, 2174, 53, 57)
    assert c2 & {a, b} == {a} and ambient <= 2**16
    print(f"  ordinary outer L1=4: four-sets={nq}, queries={steps-1}, |C2|={len(c2)}, pair sites retained={[a]}")
    for table, expected in (("ordinary", (42, 54, 2)), ("final", (0, 110, 0))):
        live, _, _, edges, _, steps, _ = refine(sorted(c2), enlarged, 2, table=table)
        assert (steps-1, len(live), len(edges)) == expected
        print(f"  last stage ({table}, L=2): queries={steps-1}, |U|={len(live)}, |E|={len(edges)}")


def compact_core():
    """Finite support and arithmetic for the paper construction at M=5^16."""
    h = 5**7
    assert M == 25*h**2
    modulus = h*h + h + 1
    assert (h-1)*modulus < (h+1)*h**2  # mean Singer occupancy exceeds h-1
    core = (25, 21, 1, 5, 11, 13, 17, 3, 9)
    pairs = ((4, 6), (12, 16))
    marks = {v for pair in pairs for v in pair}
    assert is_sidon(marks) and set(core).isdisjoint(marks)
    assert (set(core) | marks) <= set(range(1, 26)) - {7}
    offsets = {(f-7) % 25 for f in marks}
    sums = {(a+b) % 25 for a in offsets for b in offsets}
    assert len(offsets) == 4 and 0 not in offsets and sums.isdisjoint(offsets | {0})
    adj = {v: set() for v in core}
    for x, y in combinations(core, 2):
        if any(abs(x-y) == b-a or x+y == a+b for a, b in pairs):
            adj[x].add(y)
            adj[y].add(x)
    value, alpha = check_s1(core, adj)
    assert h-1 >= thresholds(25, "final")[3]
    print(f"compact S1: residues={core}, pairs={pairs}, seed residue=7 mod 25")
    print(f"  record offsets={sorted(offsets)}, two-mark sums mod 25={sorted(sums)}")
    print(f"  13 support edges, feasible sum={value}, alpha={alpha}. Paper bound on each row pair load: {h-1}")


def counting_bound():
    # Distribute all distinct-site pairs as evenly as possible over sums 3,...,2M-1.
    m = L**8
    h = L**7
    assert m*m == M and 4*M//h == 20*m
    for table, n in (("ordinary", 3*m), ("final", 6*m)):
        t, r = divmod(comb(n, 2), 2*M-3)
        qmin = (2*M-3)*comb(t, 2) + r*t
        load = (4*qmin + n-1)//n
        cutoff = thresholds(L**2, table)[4]
        assert load >= cutoff
        print(f"size obstruction: {table} n={n}, some vertex load >= {load}, rule-5 cutoff={cutoff}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    validate()
    for table in ("ordinary", "final"):
        replay_host(table)
    plant_small()
    residue_replay()
    compact_core()
    counting_bound()
    print("All checks passed.")
