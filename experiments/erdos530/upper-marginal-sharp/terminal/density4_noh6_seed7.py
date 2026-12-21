"""Replay the stretched NOH6 layouts and separate repeated same-side record distances."""
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_region as region

noh6 = region.noh6
B = (0, 11, 24, 34)  # the three-helper record, including its mark at index zero
GAPS = {b - a for a, b in combinations(B, 2)}
assert len(GAPS) == 6


def layout(seed):
    with patch.object(noh6, "draw_positions", region.mono.draw_positions_mid):
        old = noh6.make_host(6, "ordinary", 8, 3, 9216, seed)
    coords = region.region_coordinates(old)
    factor = region.choose_factor(old, coords)
    return region.stretch(old, coords, factor), factor


def family_pairs(host, steps):
    """Same-side pairs by (pool, record, side, offsets). Check against the actual helpers."""
    families = defaultdict(list)
    helpers = set(host["helpers"])
    for left, right in host["marks"]:
        _, j, record = host["kind"][left]
        s = steps[j]
        for b in B[1:]:
            assert (left - s * b, right + s * b) in helpers
        for a, b in combinations(B, 2):
            delta = s * (b - a)
            families[delta].append((j, record, "L", a, b, left - s * b, left - s * a))
            families[delta].append((j, record, "R", a, b, right + s * a, right + s * b))
    assert sum(map(len, families.values())) == len(host["marks"]) * 12
    return families


def separated_steps(host, steps):
    """Keep each step as large as possible without sharing an earlier family's distance."""
    chosen, used = [], set()
    for ruler, old in zip(host["labels"], steps):
        minimum = max(ruler[-1] + 1, host["S"] // min(GAPS) + 1)
        for s in range(old, minimum - 1, -1):
            family = {s * b for b in GAPS}
            if used.isdisjoint(family):
                chosen.append(s)
                used.update(family)
                break
        else:
            raise ValueError("no admissible inward step for this pool")
    return chosen


def move_helpers(host, chosen):
    """Reposition only the three symmetric helper pairs of each marked record."""
    kind = host["kind"].copy()
    for u, v in host["helpers"]:
        del kind[u], kind[v]
    helpers = []
    for u, v in host["marks"]:
        _, j, record = kind[u]
        for b in B[1:]:
            x, y = u - chosen[j] * b, v + chosen[j] * b
            assert x not in kind and y not in kind and x < u < v < y
            assert x + y == u + v
            helpers.append((x, y))
            kind[x] = kind[y] = ("helper", j, record)
    blocks = [[] for _ in chosen]
    for x, (_, j, _) in kind.items():
        blocks[j].append(x)
    out = dict(host, helpers=helpers, kind=kind, host=set(kind), blocks=list(map(sorted, blocks)))
    assert len(out["host"]) == len(host["host"]) and max(out["host"]) == max(host["host"])
    for old_block, new_block in zip(host["blocks"], out["blocks"]):
        assert old_block[0] <= new_block[0] and old_block[-1] == new_block[-1]
    for j, counts in enumerate(region.split.region_differences(out)):
        short = {d: n for d, n in counts.items() if d <= host["S"]}
        lengths = {v - u: 1 for u, v in out["marks"] if kind[u][1] == j}
        assert short == lengths
    assert noh6.d4r.is_sidon(out["target"])
    return out


def load_split(host, ref, pair):
    """Count disjoint completions by difference or sum directly from the host."""
    x, y = pair
    delta, total = y - x, x + y
    kind = host["kind"]
    j = kind[x][1]
    assert j == kind[y][1] and x < y
    others = host["host"] - {x, y}
    terms, completions = Counter(), set()
    for u in others:
        for relation, v in (("diff", u + delta), ("sum", total - u)):
            if v <= u or v not in others:
                continue
            assert (u, v) not in completions
            completions.add((u, v))
            ku, kv = kind[u], kind[v]
            assert ku[1] == kv[1]
            place = "own" if ku[1] == j else "cross"
            assert place == "own" or relation == "diff"
            types = ("rr", "wr", "ww")[int(ku[0] == "wheel") + int(kv[0] == "wheel")]
            terms[place, relation, types] += 1
    indices = ref.by_pair.get(pair, ())
    indexed = {tuple(sorted(z for z in ref.quads[i] if z != x and z != y)) for i in indices}
    assert completions == indexed and sum(terms.values()) == len(indices)
    return terms


def initial(host):
    ref = noh6.d4r.BlockRefiner(host, 6, "ordinary")
    bad, _ = noh6.d4r.initial_loads(ref, host)
    return ref, dict(bad)


def run(seed):
    host, g = layout(seed)
    steps = [g * (D[-1] + 1) for D in host["labels"]]
    families = family_pairs(host, steps)
    collisions = {d: rows for d, rows in families.items() if len({r[0] for r in rows}) > 1}
    ref, bad = initial(host)
    assert len(bad) == (40 if seed == 7 else 0)
    failing_rows = [row for rows in collisions.values() for row in rows if row[-2:] in bad]
    assert {r[-2:] for r in failing_rows} == bad.keys()

    chosen = separated_steps(host, steps)
    fixed = move_helpers(host, chosen)
    assert all(len({r[0] for r in rows}) == 1 for rows in family_pairs(fixed, chosen).values())
    if steps == chosen:
        assert fixed == host
        new_ref, new_bad = ref, bad
    else:
        new_ref, new_bad = initial(fixed)
    assert not new_bad

    groups = Counter()
    for j, rec, side, a, b, x, y in sorted(failing_rows):
        pair = (x, y)
        split = load_split(host, ref, pair)
        assert split == {("own", "diff", "rr"): 19, ("cross", "diff", "rr"): 20}
        assert y - x == 3360 and bad[pair] == 39 and host["T"] == 36
        # Same record and same two side offsets after the inward displacement.
        shrink = steps[j] - chosen[j]
        new = (x + shrink * b, y + shrink * a) if side == "L" else (x - shrink * a, y - shrink * b)
        after = load_split(fixed, new_ref, new)
        new_rr = after["own", "diff", "rr"]
        new_cross = after["cross", "diff", "rr"]
        assert sum(after.values()) == new_rr + new_cross == 19 and new_cross == 0
        groups[j, a, b] += 1
        wr = sum(n for (_, _, kind), n in split.items() if kind == "wr")
        ww = sum(n for (_, _, kind), n in split.items() if kind == "ww")
        sums = sum(n for (_, relation, _), n in split.items() if relation == "sum")
        print(f"  pool={j} rec={rec} {side} B=({a},{b}) x={x} y={y} d={y-x} "
              f"own_rr={split['own','diff','rr']} cross_rr={split['cross','diff','rr']} "
              f"wr={wr} ww={ww} sum={sums} load={bad[pair]} T={host['T']} "
              f"new_d={new[1]-new[0]} new_own_rr={new_rr} new_cross_rr={new_cross} new_load={sum(after.values())}")
    edits = [(j, s, t) for j, (s, t) in enumerate(zip(steps, chosen)) if s != t]
    print(f"seed={seed} g={g} shared_d={sorted(collisions)} "
          f"shared_pairs={sum(map(len, collisions.values()))} failures={len(bad)} "
          f"groups={sorted(groups.items())} step_edits={edits} new_failures={len(new_bad)} "
          f"M={max(host['host'])} new_M={max(fixed['host'])}", flush=True)


if __name__ == "__main__":
    print("ordinary L=6 k=8 h=3 P=9216 w=33 T=36; zero-based pools and records")
    for seed in range(1, 11):
        run(seed)
