"""Record indices on larger greedy families and deterministic replacements at the RANDOM rows."""
import argparse
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_alpha as alpha
import density4_hostm as hostm
import density4_random as d4
import density4_wr as wr
import density4_random_wr as random_wr

LEVEL, TABLE, H, P = alpha.LEVEL, alpha.TABLE, alpha.H, alpha.P

HELPERS = [0, 11, 24, 34]  # The h=3 formula in WR.make_pool_fixed.
EDGES = [tuple(sorted(edge)) for edge in d4.WHEEL_EDGES]


def edge_lengths(ruler):
    return [ruler[y] - ruler[x] for x, y in EDGES]


def report_draw(k, seed, rule, indices):
    largest = max(map(max, indices))
    pools = [j for j, values in enumerate(indices) if max(values) == largest]
    print(f"k={k} seed={seed} {rule} alpha={largest} pools={pools} "
          f"alpha/k={Fraction(largest, k)}", flush=True)


def wr_stream(k, seed):
    return alpha.RegionRandom(f"density4_wr:greedy:{LEVEL}:{TABLE}:{k}:{H}:{P}:{seed}")


def survey(k, seed):
    rulers = list(wr.greedy(k))
    specs = [dict(S=ruler[-1], B=HELPERS, lengths=edge_lengths(ruler)) for ruler in rulers]
    threshold = d4.thresholds(LEVEL, TABLE)[3]
    stream = wr_stream(k, seed)
    used, targets = set(), set()
    wr_indices = []
    for j, (ruler, spec) in enumerate(zip(rulers, specs)):
        collision = targets.intersection(spec["lengths"])
        if collision:
            print(f"k={k} seed={seed} WR blocked_pool={j} fixed_difference={min(collision)}")
            break
        pool = wr.make_pool_fixed(stream, threshold, H, P, 31, used, targets, D=ruler)
        assert (pool["B"], pool["lengths"]) == (HELPERS, spec["lengths"])
        wr_indices.append(pool["A"])
    else:
        report_draw(k, seed, "WR", wr_indices)

    tag = f"greedy L={LEVEL} {TABLE} k={k}"
    if seed != 1:
        tag += f" seed={seed}"
    stream = alpha.RegionRandom(f"density4_steps:{tag}")
    targets = set()
    prime_indices = []
    for j, (spec, step) in enumerate(zip(specs, hostm.st.new_steps(specs))):
        collision = targets.intersection(spec["lengths"])
        if collision:
            print(f"k={k} seed={seed} STEPS blocked_pool={j} fixed_difference={min(collision)}")
            break
        stride, offset = alpha.geometry(spec, step)
        prime_indices.append(d4.draw_region(stream, stride, offset, spec["lengths"], targets))
    else:
        report_draw(k, seed, "STEPS", prime_indices)


def replacement_indices(pools):
    # ALPHA returns the largest index. Record its ten-index choices as it makes them.
    chosen = []
    greedy = alpha.greedy_indices

    def collect(forbidden):
        indices = greedy(forbidden)
        chosen.append(indices)
        return indices

    with patch.object(alpha, "greedy_indices", collect):
        largest = alpha.deterministic_regions(pools, [p["step"] for p in pools])
    assert len(chosen) == len(pools) and max(map(max, chosen)) == largest
    return chosen


def reindex(pool, indices):
    """Translate each record as a unit, then update the WR wheel offset and reserved width."""
    stride, offset = alpha.geometry(pool, pool["step"])
    assert (stride, offset) == (pool["Rr"], pool["c"])
    record_size = 2 * len(pool["B"])
    assert len(pool["region"]) == record_size * len(indices)
    region = [x + stride * (indices[i // record_size] - pool["A"][i // record_size])
              for i, x in enumerate(pool["region"])]
    rho = stride * max(indices) + pool["bw"]
    wheel_extent = pool["slot"] * (pool["P"] - 1) + pool["S"]
    omega = max(wheel_extent, rho) + rho + 1
    wheel = [x + omega - pool["omega"] for x in pool["wheel"]]
    return dict(pool, A=indices, region=region, wheel=wheel, rho=rho, omega=omega,
                width=omega + wheel_extent)


def assemble(pools):
    # Use WR's existing adapter to recover marks, helpers and rows, then RANDOM's host builder.
    with patch.object(wr, "make_pool_fixed", side_effect=pools) as supply:
        with patch.object(d4, "make_pool", random_wr.make_pool_wr):
            host = d4.make_host(LEVEL, TABLE, len(pools), H, pools[0]["P"], 1)
    assert supply.call_count == len(pools)
    assert max(host["host"]) == hostm.st.host_M(pools)[0]
    return host


def test_layout(name, host, largest):
    k, threshold = host["k"], host["T"]
    ref = d4.BlockRefiner(host, LEVEL, TABLE, check_quads=len(host["host"]) <= d4.QUAD_CHECK_MAX)
    bad, maxima = d4.initial_loads(ref, host)
    endpoint = max(host["host"])
    print(f"{name} k={k} P={host['P']} alpha={largest} M={endpoint}"
          f" bad_pairs={len(bad)} max_nonmark/T={max(maxima.values())}/{threshold}", flush=True)
    result = ref.run("lex")
    _, end, v = d4.end_stats(result, LEVEL, TABLE)
    if bad:
        certified = sum(d4.wheel_cert_ok([row], result["adj"]) for row in host["rows"])
        print(f"  reject initial; max_bad_load={max(n for _, n in bad)}"
              f" lex_ok={d4.lex_ok(host, result)} end/V={end}/{v}"
              f" lex_wheels={certified}/{len(host['rows'])} lex_ratio={certified / (endpoint * v) ** (1 / 3):.9f}")
        return
    if end >= v or not d4.lex_ok(host, result):
        print(f"  reject lex; end/V={end}/{v}")
        return
    # Use the full RANDOM replay with only its grid search replaced by this verified candidate.
    with patch.object(d4, "search", return_value=(host, ref, maxima, H)):
        ratio = d4.replay(LEVEL, TABLE, k, 1)
    t = len(host["rows"])
    assert ratio == t / (endpoint * v) ** (1 / 3)
    print(f"  accept t={t} M={endpoint} V={v} end/V={end}/{v} ratio={ratio:.9f}", flush=True)


def loads(k):
    row = random_wr.parse_log()[LEVEL, TABLE, k]
    p = int(row["chosen"]["P"])
    assert H == int(row["chosen"]["helpers/record"])
    original = d4.make_host(LEVEL, TABLE, k, H, p, 1)
    assert max(original["host"]) == row["result"][1]
    test_layout("RANDOM original", original, "n/a")
    for family, layout in (("logged", wr.layout_logged), ("greedy", wr.layout_greedy)):
        old, _ = layout(LEVEL, TABLE, k, H, p, 1)
        tag = f"{family} L={LEVEL} {TABLE} k={k}"
        new = hostm.st.restep(old, hostm.st.new_steps(old), tag)
        if family == "logged":
            assert [pl["D"] for pl in old] == original["labels"]
        for rule, pools in (("WR", old), ("STEPS", new)):
            indices = replacement_indices(pools)
            det = [reindex(pl, a) for pl, a in zip(pools, indices)]
            test_layout(f"{family} {rule} drawn", assemble(pools), max(max(pl["A"]) for pl in pools))
            test_layout(f"{family} {rule} deterministic", assemble(det), max(map(max, indices)))


def greedy_rulers(k):
    """Bit-set evaluation of the same least-available-mark search as wr.greedy."""
    used = 0
    for count in range(1, k + 1):
        marks, own = [0], 0
        while len(marks) < 6:
            forbidden = (1 << (marks[-1] + 1)) - 1
            occupied = used | own
            for a in marks:
                forbidden |= occupied << a
            first_free_bit = (forbidden + 1) & ~forbidden
            x = first_free_bit.bit_length() - 1
            for a in marks:
                own |= 1 << (x - a)
            marks.append(x)
        assert own.bit_count() == 15 and not (own & used)
        used |= own
        prefix = (1 << (count + 1)) - 2  # every length in 1..count has appeared
        assert used & prefix == prefix
        yield marks


def minimum_gap(left, right, stride, shorts):
    offsets = (0, right, -left, right - left)
    gap = 1
    while any(stride * gap + offset in shorts for offset in offsets):
        gap += 1
    return gap


def span_bound(lengths, stride, shorts):
    """Each adjacent gap must pass its own four tests; all nine gaps are distinct."""
    minima = [minimum_gap(left, right, stride, shorts)
              for left, right in zip(lengths, lengths[1:])]
    previous = total = 0
    for minimum in sorted(minima):
        previous = max(minimum, previous + 1)
        total += previous
    return minima, total


def any_order_bound(lengths, stride, shorts):
    """Minimum adjacent-gap cost over every order of the ten distinct record lengths."""
    count = len(lengths)
    cost = {(e, f): minimum_gap(lengths[e], lengths[f], stride, shorts)
            for e in range(count) for f in range(count) if e != f}
    best = {}
    for mask in range(1, 1 << count):
        for f in range(count):
            if mask & (1 << f):
                previous = mask ^ (1 << f)
                best[mask, f] = min((best[previous, e] + cost[e, f] for e in range(count)
                                     if previous & (1 << e)), default=0)
    return min(best[(1 << count) - 1, f] for f in range(count))


def forced_rulers(first, stride, k):
    """Prefix of one sequence whose n-th foreign ruler reserves exactly one multiple of R."""
    rulers = [first]
    used = d4.diffs(first)
    assert max(used) < stride
    for n in range(1, k):
        marks = [0, stride * n]
        own = {marks[1]}
        assert own.isdisjoint(used)
        while len(marks) < 6:
            x = marks[-1] + 1
            while any(x - a in used or x - a in own or (x - a) % stride == 0 for a in marks):
                x += 1
            assert x <= marks[-1] + 150 * (n + 1) + 12
            own.update(x - a for a in marks)
            marks.append(x)
        assert len(own) == 15 and own.isdisjoint(used)
        assert {d for d in own if d % stride == 0} == {stride * n}
        used.update(own)
        rulers.append(marks)
    return rulers


def blocked_examples():
    """Recover the concrete endpoint collisions without replaying the intervening draws."""
    k = 128
    rulers = list(greedy_rulers(k))
    threshold = d4.thresholds(LEVEL, TABLE)[3]
    maximum_short = max(d for ruler in rulers for d in edge_lengths(ruler))
    for ruler in rulers[1:]:
        spec = dict(S=ruler[-1], B=HELPERS)
        stride, _ = alpha.geometry(spec, spec["S"] + 1)
        assert stride - spec["S"] > maximum_short
    for seed, expected_pool in ((1, 66), (3, 83)):
        pool = wr.make_pool_fixed(wr_stream(k, seed), threshold, H, P, 31, set(), set(), D=rulers[0])
        sites = [pool["Rr"] * a + pool["c"] + offset
                 for a, d in zip(pool["A"], pool["lengths"]) for offset in (0, d)]
        pairs = {y - x: (x, y) for x, y in combinations(sites, 2)}
        assert len(pairs) == 190
        hits = [(j, edge, d) for j, ruler in enumerate(rulers[1:], 1)
                for edge, d in enumerate(edge_lengths(ruler)) if d in pairs]
        assert len(hits) == 1
        j, edge, length = hits[0]
        assert j == expected_pool
        print(f"k={k} seed={seed} WR first_pool_pair={pairs[length]} "
              f"foreign_pool={j} edge={edge} length={length}", flush=True)


def bounds():
    checkpoints = (1, 64, 128, 512, 1024, 2048, 4096, 8192, 16384, 32768)
    original = wr.greedy(128)
    foreign = set()
    for k, ruler in enumerate(greedy_rulers(max(checkpoints)), 1):
        if k <= 128:
            assert ruler == next(original)
        lengths = edge_lengths(ruler)
        if k == 1:
            first = lengths
            pool = dict(S=ruler[-1], B=HELPERS)
            strides = [alpha.geometry(pool, s)[0]
                       for s in (pool["S"] + 1, hostm.st.new_steps([pool])[0])]
        else:
            assert foreign.isdisjoint(lengths)
            foreign.update(lengths)
        if k in checkpoints:
            assert len(foreign) == 10 * (k - 1)
            for rule, stride in zip(("WR", "STEPS"), strides):
                gaps, bound = span_bound(first, stride, foreign)
                print(f"k={k} {rule} R0={stride} adjacent_min={gaps} alpha_at_least={bound}",
                      flush=True)
                if k == max(checkpoints):
                    print(f"k={k} {rule} any_record_order_alpha_at_least="
                          f"{any_order_bound(first, stride, foreign)}", flush=True)

    first_ruler = next(wr.greedy(1))
    for rule, stride in zip(("WR", "STEPS"), strides):
        sequence = forced_rulers(first_ruler, stride, 32)
        for k in (2, 8, 32):
            rulers = sequence[:k]
            shorts = {d for ruler in rulers[1:] for d in edge_lengths(ruler)}
            assert {stride * n for n in range(1, k)} <= shorts
            span = max(r[-1] for r in rulers)
            assert span <= stride * (k - 1) + 600 * k + 48
            _, bound = span_bound(first, stride, shorts)
            assert bound >= 9 * k + 36
            print(f"prescribed k={k} {rule} max_S={span} alpha_at_least={9*k+36}", flush=True)

    blocked_examples()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    draw = commands.add_parser("survey")
    draw.add_argument("k", type=int, choices=[32, 48, 64, 128])
    draw.add_argument("seed", type=int, choices=range(1, 6))
    load = commands.add_parser("loads")
    load.add_argument("k", type=int, choices=[2, 4, 8])
    commands.add_parser("bounds")
    args = parser.parse_args()
    if args.mode == "loads":
        loads(args.k)
    elif args.mode == "bounds":
        bounds()
    else:
        survey(args.k, args.seed)
