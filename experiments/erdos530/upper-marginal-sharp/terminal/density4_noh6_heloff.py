"""P6μ2: classify the k=16 region-rule rejections and rerun seeds 1-10 under the inward helper-offset rule.

Imports P6λ's checker (density4_noh6_seed7.py) for the family enumeration, the inward step search,
the helper move and the independent load split, and P6ζ's region stretch.  Nothing is redefined
except the k=16 layout and the classification of failing pairs by shared same-side distance.
Usage: python3 -IB density4_noh6_heloff.py [workers] [seed ...]
       python3 -IB density4_noh6_heloff.py check [workers] [seed ...]
The "check" mode runs REGION's check_row, unmodified, on each moved layout: region.stretch is wrapped so
that its scale-1 call is the original and its call at the chosen factor returns the moved host.  It
prints check_row's own line (pairs, max load/T, verdict) and the terminal load; default output is unchanged.
"""
import io
import sys
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_seed7 as seed7

region, noh6 = seed7.region, seed7.noh6
L, K, H, P = 6, 16, 3, 9216  # the REGION_K row
C = sorted(seed7.GAPS)  # positive differences of B = (0, 11, 24, 34)


def layout(seed):
    with patch.object(noh6, "draw_positions", region.mono.draw_positions_mid):
        old = noh6.make_host(L, "ordinary", K, H, P, seed)
    coords = region.region_coordinates(old)
    g = region.choose_factor(old, coords)
    return old, region.stretch(old, coords, g), g


def end_test(host, ref, bad):
    """REGION's verdict, unchanged: initial test, then the lex run and end statistics."""
    if bad:
        marks = set(host["marks"])
        fm = sum(p in marks for p in bad)
        return False, f"initial-fail(marks={fm},others={len(bad) - fm})"
    res = ref.run("lex")
    _, last, V = noh6.d4r.end_stats(res, L, "ordinary")
    ok = last < V and noh6.d4r.lex_ok(host, res)
    return ok, f"{'accept' if ok else 'lex-fail'}({last}/{V})"


def run(seed):
    out = io.StringIO()
    with redirect_stdout(out):
        old, host, g = layout(seed)
        steps = [g * (D[-1] + 1) for D in host["labels"]]
        families = seed7.family_pairs(host, steps)
        shared = {d: rows for d, rows in families.items() if len({r[0] for r in rows}) > 1}
        ref, bad = seed7.initial(host)
        before_ok, before = end_test(host, ref, bad)
        # Classification of every failing pair.
        where = {}
        for d, rows in families.items():
            for row in rows:
                where[row[-2:]] = (d, row)
        classes = Counter()
        for pair in sorted(bad):
            split = seed7.load_split(host, ref, pair)
            assert sum(split.values()) == bad[pair] >= host["T"]
            if pair not in where:
                cls = "not-same-side"
            else:
                d, row = where[pair]
                m = len({r[0] for r in families[d]})
                recs = Counter(r[0] for r in families[d])
                own = split.get(("own", "diff", "rr"), 0)
                cross = split.get(("cross", "diff", "rr"), 0)
                seed7_type = (m >= 2 and own == recs[row[0]] - 1
                              and cross == sum(recs.values()) - recs[row[0]]
                              and own + cross == bad[pair])
                cls = f"shared(m={m})" if seed7_type else f"other(m={m})"
            classes[cls] += 1
            j, rec, side, a, b = where[pair][1][:5] if pair in where else ("?",) * 5
            print(f"  seed={seed} pool={j} rec={rec} {side} B=({a},{b}) x={pair[0]} y={pair[1]} "
                  f"d={pair[1]-pair[0]} load={bad[pair]} split={sorted(split.items())} class={cls}")
        # The inward helper-offset rule.
        chosen = seed7.separated_steps(host, steps)
        fixed = seed7.move_helpers(host, chosen)
        fam2 = seed7.family_pairs(fixed, chosen)
        assert all(len({r[0] for r in rows}) == 1 for rows in fam2.values())  # disjoint s'_j C
        sets = [{s * c for c in C} for s in chosen]
        assert all(sets[i].isdisjoint(sets[j]) for i in range(K) for j in range(i))
        if chosen == steps:
            assert fixed == host
            new_ok, new = before_ok, before
        else:
            new_ref, new_bad = seed7.initial(fixed)
            new_ok, new = end_test(fixed, new_ref, new_bad)
        M0, M = max(old["host"]), max(host["host"])
        assert max(fixed["host"]) == M
        edits = [(j, s, t) for j, (s, t) in enumerate(zip(steps, chosen)) if s != t]
    text = out.getvalue() + (f"seed={seed} g={g} shared_d={sorted(shared)} shared_pairs={sum(map(len, shared.values()))} "
          f"failures={len(bad)} classes={sorted(classes.items())} before={before} "
          f"step_edits={edits} after={new} M0={M0} M'={M} M'/M0={float(Fraction(M, M0)):.6f}")
    return text, new_ok, Fraction(M, M0), len(bad), sum(classes[c] for c in classes if c.startswith("shared"))


def moved(seed):
    old, host, g = layout(seed)
    steps = [g * (D[-1] + 1) for D in host["labels"]]
    chosen = seed7.separated_steps(host, steps)
    fixed = seed7.move_helpers(host, chosen)
    sets = [{s * c for c in C} for s in chosen]
    assert all(sets[i].isdisjoint(sets[j]) for i in range(K) for j in range(i))
    return g, fixed, chosen != steps


def check(seed):
    g, fixed, edited = moved(seed)
    orig = region.stretch

    def wrapped(host, coords, factor):
        if factor == 1:
            return orig(host, coords, 1)
        assert factor == g
        assert max(orig(host, coords, factor)["host"]) == max(fixed["host"])
        return fixed

    out = io.StringIO()
    with redirect_stdout(out), patch.object(region, "stretch", wrapped):
        ok, n, ratio = region.check_row(L, K, P, seed)
    return f"moved={edited} " + out.getvalue().strip(), ok, ratio


def main_check():
    args = sys.argv[2:]
    workers = int(args[0]) if args else 1
    seeds = [int(s) for s in args[1:]] or list(range(1, 11))
    print(f"check_row on moved layouts: ordinary L={L} k={K} P={P}", flush=True)
    res = []
    with Pool(workers) as pool:
        for text, ok, ratio in pool.imap(check, seeds, chunksize=1):
            print(text, flush=True)
            res.append((ok, ratio))
    print(f"row L={L} k={K} P={P} seeds={seeds[0]}..{seeds[-1]} check_row_accepted={sum(r[0] for r in res)}/{len(res)} "
          f"max_M'/M0={float(max(r[1] for r in res)):.6f}")


def main():
    if sys.argv[1:2] == ["check"]:
        return main_check()
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    seeds = [int(s) for s in sys.argv[2:]] or list(range(1, 11))
    print(f"ordinary L={L} k={K} h={H} P={P}; zero-based pools and records; C={C}", flush=True)
    with Pool(workers) as pool:
        res = []
        for text, *r in pool.imap(run, seeds, chunksize=1):
            print(text, flush=True)
            res.append(r)
    print(f"row L={L} k={K} P={P} seeds={seeds[0]}..{seeds[-1]} accepted_after={sum(r[0] for r in res)}/{len(res)} "
          f"failing_pairs={sum(r[2] for r in res)} shared_type={sum(r[3] for r in res)} "
          f"max_M'/M0={float(max(r[1] for r in res)):.6f}")


if __name__ == "__main__":
    main()
