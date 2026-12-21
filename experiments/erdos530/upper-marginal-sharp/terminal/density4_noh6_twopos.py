"""Check the two-position wheel-pair formula against BlockRefiner."""
import sys
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_mono as mono
from density4_noh6_split import region_differences


def region_terms(host):
    """Positive differences of region pairs and wheel–region pairs, across all pools."""
    rr = sum(region_differences(host), Counter())
    wr = Counter()
    for block in host["blocks"]:
        region = [x for x in block if host["kind"][x][0] != "wheel"]
        wheel = [x for x in block if host["kind"][x][0] == "wheel"]
        assert max(region) < min(wheel)
        wr.update(x - z for x in wheel for z in region)
    return rr, wr


def check_layout(level, k, host):
    ref = mono.d4r.BlockRefiner(host, level, "ordinary")
    rr, wr = region_terms(host)
    checked = at_threshold = 0
    max_equal = max_unequal = max_rr = max_wr = 0
    for j, positions in enumerate(host["noh6"]["pos"]):
        pos = set(positions)
        labels = host["labels"][j]
        slot = host["noh6"]["slots"][j]
        rows = {host["kind"][row[0]][2]: row for row in host["rows"]
                if host["kind"][row[0]][1] == j}
        assert len(pos) == host["w"] and rows.keys() == pos
        assert list(labels) == sorted(labels) and mono.d4r.is_sidon(labels)
        assert labels[0] == 0 and slot > 2 * labels[-1]
        for row_pos, row in rows.items():
            assert tuple(x - row[0] for x in row) == tuple(labels)
            assert row[0] - rows[positions[0]][0] == slot * (row_pos - positions[0])
        centres = mono.ap_centres(positions)
        assert max(centres.values()) <= 1
        for i, prime in enumerate(host["noh6"]["u"]):
            if i != j:
                assert len({p % prime for p in pos}) == len(pos)

        n_gap = Counter(q - p for p, q in combinations(positions, 2))
        n_sum = Counter(p + q for p, q in combinations(positions, 2))
        for p, q in combinations(positions, 2):
            gap, total = q - p, p + q
            extensions = int(p - gap in pos) + int(q + gap in pos)
            mid = int(total % 2 == 0 and total // 2 in pos)
            equal = len(labels) * n_gap[gap] + n_sum[total] - 2 - extensions
            unequal = n_gap[gap] + 2 * n_sum[total] + mid - 2
            assert unequal <= len(pos) - 1 + 2 * min(centres[p], centres[q])
            for a, x in enumerate(rows[p]):
                for b, y in enumerate(rows[q]):
                    delta = y - x
                    region, mixed = rr[delta], wr[delta]
                    ww = equal if a == b else unequal
                    expected = ww + region + mixed
                    quads = ref.by_pair.get((x, y), ())
                    assert len(quads) == expected, (j, p, q, a, b, expected, len(quads))
                    if region or mixed:
                        # Check which sites supplied each extra completion.
                        indexed = [0, 0, 0]
                        for index in quads:
                            u, v = [z for z in ref.quads[index] if z != x and z != y]
                            ku, kv = host["kind"][u], host["kind"][v]
                            assert ku[1] == kv[1]
                            wheels = int(ku[0] == "wheel") + int(kv[0] == "wheel")
                            if wheels == 2:
                                assert ku[1] == j
                            elif wheels == 1:
                                assert ku[1] != j
                            indexed[wheels] += 1
                        assert indexed == [region, mixed, ww]
                    if a == b:
                        max_equal = max(max_equal, expected)
                    else:
                        max_unequal = max(max_unequal, expected)
                    max_rr, max_wr = max(max_rr, region), max(max_wr, mixed)
                    at_threshold += int(expected >= host["T"])
                    checked += 1
    assert checked == k * comb(host["w"], 2) * 36
    return checked, max_equal, max_unequal, max_rr, max_wr, at_threshold


def witness_positions(_rng, P, w, mods):
    """Paired ternary positions with distinct residues modulo the other pool's prime."""
    assert (P, w) == (4608, 33) and mods in ([37], [41])
    candidates = sorted(sum(bit * 3 ** i for i, bit in enumerate(bits, 1))
                        for bits in product((0, 1), repeat=7))
    pos = []
    for residue in range(0, 33, 2):
        x = next(t for t in candidates if t % mods[0] == residue)
        pos.append(x)
        if residue < 32:
            pos.append(x + 1)
    assert max(pos) < P and len({x % mods[0] for x in pos}) == w
    assert max(mono.ap_centres(pos).values()) == 0
    return sorted(pos)


def check_witness():
    with patch.object(mono.n6, "draw_positions", witness_positions):
        host = mono.n6.make_host(6, "ordinary", 2, 3, 4608, 1)
    positions = host["noh6"]["pos"][0]
    assert positions[:2] == [0, 1] and 2 not in positions
    assert sum(p + 1 in positions for p in positions) == 16
    ref = mono.d4r.BlockRefiner(host, 6, "ordinary")
    x, y = [row[0] for row in host["rows"] if host["kind"][row[0]][1:] in ((0, 0), (0, 1))]
    quads = ref.by_pair[x, y]
    within_ww = sum(all(host["kind"][z][:2] == ("wheel", 0) for z in ref.quads[i])
                    for i in quads)
    assert within_ww == 95 and len(quads) >= host["T"]
    print(f"Admissible paired positions, L=6 k=2 P=4608 (deterministic witness): "
          f"pool=0 p=0 q=1 d1=d2=0 sites=({x},{y}) "
          f"within_ww={within_ww} full={len(quads)} T={host['T']}")


def main():
    tables = mono.n6.logged_random()
    print("All two-position pairs, midpoint draw, ordinary table, h=3")
    print("L k P seed T pairs max_equal max_unequal max_rr max_wr pairs_ge_T")
    with patch.object(mono.n6, "draw_positions", mono.draw_positions_mid):
        for level, k in mono.ROWS:
            P = tables[level, k]["P"]
            for seed in range(1, 6):
                host = mono.n6.make_host(level, "ordinary", k, 3, P, seed)
                result = check_layout(level, k, host)
                print(level, k, P, seed, host["T"], *result, flush=True)
    check_witness()


if __name__ == "__main__":
    main()
