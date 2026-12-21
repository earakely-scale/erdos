"""Replay a cross-pool region contribution to a same-position wheel pair."""
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_mono as mono
import density4_noh6 as noh6


def region_differences(host):
    """Index pairs of region sites by their positive difference in each pool."""
    by_pool = []
    for block in host["blocks"]:
        region = [x for x in sorted(block) if host["kind"][x][0] != "wheel"]
        by_pool.append(Counter(b - a for a, b in combinations(region, 2)))
    return by_pool


def replay(level, k, h, P, seed):
    host = noh6.make_host(level, "ordinary", k, h, P, seed)
    rule, w = host["noh6"], host["w"]
    positions = mono.pos_lists(host, k)
    assert rule["c"] == 2 * max(D[-1] for D in host["labels"]) + 1
    assert rule["base"] >= w and rule["u"] == noh6.primes_from(rule["base"], k)
    assert rule["slots"] == [rule["c"] * q for q in rule["u"]]
    for i, pos in enumerate(positions):
        assert pos == rule["pos"][i] and len(pos) == w
        for j, prime in enumerate(rule["u"]):
            if i != j:
                assert len({p % prime for p in pos}) == w

    ref = noh6.d4r.BlockRefiner(host, level, "ordinary")
    edge_indices = {tuple(sorted(edge)) for edge in mono.WHEEL_EDGES}
    centres = [mono.ap_centres(pos) for pos in positions]
    region_counts = region_differences(host)
    kind = host["kind"]
    checked = failures = 0
    witness = None
    for row in host["rows"]:
        _, j, p = kind[row[0]]
        for a, b in combinations(range(6), 2):
            x, y = row[a], row[b]
            e = y - x
            extra = sum(count[e] for i, count in enumerate(region_counts) if i != j)
            within = w - 1 + 2 * centres[j][p] + int((a, b) in edge_indices)
            assert len(ref.by_pair[x, y]) == within + extra
            checked += 1
            if extra:
                failures += 1
                if witness is None:
                    witness = (j, p, a, b, x, y, within, extra)
    assert checked == 15 * k * w and witness is not None
    j, p, a, b, x, y, within, extra = witness
    e = y - x
    # List all cross-pool completions for the witness from the four-set index.
    cross = []
    for index in ref.by_pair[x, y]:
        u, v = sorted(z for z in ref.quads[index] if z not in (x, y))
        if kind[u][1] != j or kind[v][1] != j:
            assert kind[u][1] == kind[v][1] != j and v - u == e
            assert kind[u][0] != "wheel" and kind[v][0] != "wheel"
            cross.append((u, v))
    assert len(set(cross)) == len(cross) == extra
    # Independently count every possible completion of this pair in the raw host.
    other_sites = host["host"] - {x, y}
    raw = {(u, u + e) for u in other_sites if u + e in other_sites}
    raw.update((u, x + y - u) for u in other_sites
               if u < x + y - u and x + y - u in other_sites)
    indexed = {tuple(sorted(z for z in ref.quads[n] if z not in (x, y)))
               for n in ref.by_pair[x, y]}
    assert raw == indexed and len(raw) == within + extra
    u, v = min(cross)
    print(f"L={level} ordinary k={k} h={h} P={P} seed={seed} w={w}")
    print(f"c={rule['c']} base={rule['base']} primes={rule['u']} slots={rule['slots']}")
    print(f"Same-position pairs checked={checked}, with positive cross-pool load={failures}")
    print(f"Wheel pool={j} p={p} D={host['labels'][j]} index pair=({a}, {b})")
    print(f"Wheel sites=({x}, {y}), difference={e}, A(p)={centres[j][p]}, "
          f"edge={int((a, b) in edge_indices)}")
    print(f"Within-pool load={within}, cross-pool load={extra}, initial load={len(ref.by_pair[x, y])}")
    print(f"Matching region sites=({u}, {v}), tags={kind[u]}, {kind[v]}")
    print(f"Region pool ruler={host['labels'][kind[u][1]]}")
    print(f"x+v = y+u = {x + v}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    replay(6, 8, 3, 4608, 7)
