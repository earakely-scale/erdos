"""Stretch the record regions of a NOH6 midpoint host and replay its initial loads."""
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_mono as mono
import density4_noh6 as noh6
import density4_noh6_split as split


def region_coordinates(host):
    """For each global region site x, return (t,z) in its pool: x - shift = t + z."""
    records = {host["kind"][u][1:]: (u, v - u) for u, v in host["marks"]}
    coords = []
    for j, block in enumerate(host["blocks"]):
        shift = 1 + host["R"] * host["idx"][j]
        sites = {}
        for x in block:
            tag, _, index = host["kind"][x]
            if tag != "wheel":
                left, d = records[j, index]
                z = d if x >= left + d else 0
                sites[x] = (x - shift - z, z)
        coords.append(sites)
    return coords


def mark_differences_unique(coords, marks, factor):
    """Differences of two marks' endpoints in the same pool, over every pool."""
    seen = set()
    for sites in coords:
        points = sorted(factor * t + z for x, (t, z) in sites.items() if x in marks)
        for a, b in combinations(points, 2):
            if b - a in seen:
                return False
            seen.add(b - a)
    return True


def choose_factor(host, coords):
    """Least integer clearing every adjacent non-mark gap and preserving target Sidon."""
    gap_bound = 1
    for sites in coords:
        ordered = [sites[x] for x in sorted(sites)]
        for (t, z), (u, v) in zip(ordered, ordered[1:]):
            if t == u:
                assert z == 0 < v
            else:
                assert t < u
                gap_bound = max(gap_bound, (host["S"] + z - v) // (u - t) + 1)
    for factor in range(gap_bound, 2 * host["S"] + 2):
        if mark_differences_unique(coords, host["target"], factor):
            return factor
    raise AssertionError("No admissible scale through 2*S_max+1")


def stretch(host, coords, factor):
    """Transport the host through the region change and recompute NOH6's two offsets."""
    widths, omegas, relative = [], [], []
    rule = host["noh6"]
    for j, sites in enumerate(coords):
        S = host["labels"][j][-1]
        rho = factor * max(t for t, z in sites.values()) + S
        slot = rule["slots"][j]
        W = slot * max(rule["pos"][j]) + S
        # Independently recover the old region bound from its final occupied wheel site.
        old_shift = 1 + host["R"] * host["idx"][j]
        old_omega = max(host["blocks"][j]) - old_shift - W
        old_rho = min(old_omega - W - 1, (old_omega - 1) // 2)
        assert old_omega == max(W, old_rho) + old_rho + 1
        assert rho == factor * (old_rho - S) + S
        omega = max(W, rho) + rho + 1
        widths.append(omega + W)
        omegas.append(omega)
        moved = {x: factor * t + z for x, (t, z) in sites.items()}
        assert min(moved.values()) >= 0 and max(moved.values()) <= rho
        relative.append(moved)

    for row in host["rows"]:
        _, j, p = host["kind"][row[0]]
        start = omegas[j] + rule["slots"][j] * p
        assert [x - row[0] for x in row] == host["labels"][j]
        relative[j].update((x, start + d) for x, d in zip(row, host["labels"][j]))

    R = 2 * max(widths) + 1
    move, blocks = {}, []
    for index, local, width in zip(host["idx"], relative, widths):
        assert len(local) == len(set(local.values())) and max(local.values()) == width
        shifted = {x: 1 + R * index + v for x, v in local.items()}
        move.update(shifted)
        blocks.append(sorted(shifted.values()))

    out = dict(host, R=R, blocks=blocks, kind={move[x]: tag for x, tag in host["kind"].items()})
    for name in ("marks", "helpers", "rows"):
        out[name] = [tuple(move[x] for x in entry) for entry in host[name]]
    out["host"] = set(out["kind"])
    out["target"] = {move[x] for x in host["target"]}
    assert len(out["host"]) == len(host["host"]) and noh6.d4r.is_sidon(out["target"])
    assert max(out["host"]) == max(1 + R * a + width for a, width in zip(host["idx"], widths))
    if factor == 1:
        assert out == host
    return out


def check_row(L, k, P, seed):
    with patch.object(noh6, "draw_positions", mono.draw_positions_mid):
        old = noh6.make_host(L, "ordinary", k, 3, P, seed)
    coords = region_coordinates(old)
    # At scale 1 verify the cost formula and recover the original host site for site.
    stretch(old, coords, 1)
    factor = choose_factor(old, coords)
    host = stretch(old, coords, factor)
    counts = split.region_differences(host)
    old_counts = split.region_differences(old) if factor > 1 else counts
    old_hits = old["w"] * sum(
        any(i != j and count[d] > 0 for i, count in enumerate(old_counts))
        for j, ruler in enumerate(old["labels"]) for d in noh6.d4r.diffs(ruler)
    )
    centres = [mono.ap_centres(pos) for pos in mono.pos_lists(host, k)]
    assert all(max(c.values()) <= 1 for c in centres)
    edges = {tuple(sorted(edge)) for edge in mono.WHEEL_EDGES}
    for i, count in enumerate(counts):
        D = host["labels"][i]
        short = {d: n for d, n in count.items() if d <= host["S"]}
        assert short == {D[b] - D[a]: 1 for a, b in edges}

    ref = noh6.d4r.BlockRefiner(host, L, "ordinary")
    n = worst = 0
    for row in host["rows"]:
        _, j, p = host["kind"][row[0]]
        for a, b in combinations(range(6), 2):
            x, y = row[a], row[b]
            assert all(i == j or count[y - x] == 0 for i, count in enumerate(counts))
            load = len(ref.by_pair[x, y])
            assert load == host["w"] - 1 + 2 * centres[j][p] + ((a, b) in edges)
            n += 1
            worst = max(worst, load)
    assert n == 15 * k * host["w"] and worst < host["T"]

    bad, _ = noh6.d4r.initial_loads(ref, host)
    accepted = False
    if bad:
        marks = set(host["marks"])
        failed_marks = sum(pair in marks for pair, _ in bad)
        verdict = f"initial-fail(marks={failed_marks},others={len(bad) - failed_marks})"
    else:
        res = ref.run("lex")
        _, last, V = noh6.d4r.end_stats(res, L, "ordinary")
        accepted = last < V and noh6.d4r.lex_ok(host, res)
        verdict = f"{'accept' if accepted else 'lex-fail'}({last}/{V})"
    old_M, M = max(old["host"]), max(host["host"])
    assert old_M <= M <= factor * old_M
    print(f"L={L} k={k} P={P} seed={seed} g={factor} M0={old_M} M={M} "
          f"old-cross-pairs={old_hits} pairs={n} max={worst}/{host['T']} {verdict}", flush=True)
    return accepted, n, Fraction(M, old_M)


def main():
    rows, seeds = mono.ROWS, range(1, 11)
    if len(sys.argv) == 4:
        L, k, seed = map(int, sys.argv[1:])
        rows, seeds = [(L, k)], [seed]
    elif len(sys.argv) != 1:
        sys.exit("usage: density4_noh6_region.py [L k seed]")
    logged = noh6.logged_random()
    for L, k in rows:
        P = logged[L, k]["P"]
        results = [check_row(L, k, P, seed) for seed in seeds]
        ratio = max(r for _, _, r in results)
        print(f"row L={L} k={k} accepted={sum(ok for ok, _, _ in results)}/{len(results)} "
              f"pairs={sum(n for _, n, _ in results)} max_M/M0={ratio}", flush=True)

    if len(sys.argv) == 1:
        print("SPLIT witness parameters, with midpoint positions:")
        check_row(6, 8, 4608, 7)


if __name__ == "__main__":
    main()
