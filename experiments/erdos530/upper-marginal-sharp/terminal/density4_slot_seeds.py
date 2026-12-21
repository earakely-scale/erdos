"""Ordinary DENSITY4_SLOT grid at seeds 2–5. Run with -IB and assertions enabled."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile
from time import monotonic
from resource import RUSAGE_SELF, getrusage

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import density4_random as random_layout
import density4_slot as slot

BUILDERS = ("pool", "common")
# Run the six priority rows first, including k=8 at L=6.
ROWS = [(6, 4), (6, 1), (6, 2), (6, 8), (8, 2), (8, 4),
        (8, 1), (10, 1), (10, 2), (10, 4)]


def run_one(L, k, seed, builder):
    started = monotonic()
    print(f"search L={L} k={k} seed={seed} builder={builder}", flush=True)
    if builder == "common":
        random_layout.make_host = slot.make_host_common
    try:
        host, _, _, h = random_layout.search(L, "ordinary", k, seed)
    finally:
        random_layout.make_host = slot.ORIG_MAKE_HOST
    V = random_layout.thresholds(L, "ordinary")[4]
    M, t = max(host["host"]), len(host["rows"])
    ratio = t / (M * V) ** (1 / 3)
    print(f"  chosen h={h} P={host['P']} M={M} t={t} V={V} ratio={ratio:.9f}")
    print(f"L={L} k={k} seed={seed} builder={builder} "
          f"wall_s={monotonic() - started:.2f} maxrss_KiB={getrusage(RUSAGE_SELF).ru_maxrss}",
          file=sys.stderr, flush=True)


def explain_common(L, k, seed, h, P):
    """Identify the failing checks at the per-pool winner of an upward move."""
    host = slot.make_host_common(L, "ordinary", k, h, P, seed)
    ref = random_layout.BlockRefiner(host, L, "ordinary")
    bad, _ = random_layout.initial_loads(ref, host)
    print(f"L={L} k={k} seed={seed} builder=common h={h} P={P}", end=" ")
    if bad:
        marks = set(host["marks"])
        wrong_marks = sum(pair in marks for pair, _ in bad)
        print(f"wrong_mark_loads={wrong_marks} wrong_nonmark_loads={len(bad) - wrong_marks}")
        return
    replay = ref.run("lex")
    _, maxv, V = random_layout.end_stats(replay, L, "ordinary")
    trace = replay["trace"]
    only_rule4 = all(rule == 4 for rule, _ in trace)
    query_set_is_marks = {query for _, query in trace} == set(host["marks"])
    wheels_ok = random_layout.wheel_cert_ok(host["rows"], replay["adj"])
    assert random_layout.lex_ok(host, replay) == (only_rule4 and query_set_is_marks and wheels_ok)
    print(f"initial_loads_ok=True max_end_load={maxv} V={V} only_rule4={only_rule4} "
          f"query_set_is_marks={query_set_is_marks} wheel_certificates={wheels_ok}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, help="directory for one log per completed search")
    parser.add_argument("--row", nargs=2, type=int, metavar=("L", "K"))
    parser.add_argument("--seed", type=int, choices=range(2, 6))
    parser.add_argument("--builder", choices=BUILDERS)
    parser.add_argument("--explain-common", nargs=2, type=int, metavar=("H", "P"),
                        help="check a single common-slot candidate at the given h and P")
    args = parser.parse_args()
    if args.row and tuple(args.row) not in ROWS:
        parser.error("row outside the SLOT grid")
    if args.explain_common:
        if not (args.row and args.seed) or args.checkpoint or args.builder:
            parser.error("--explain-common requires --row and --seed only")
        explain_common(*args.row, args.seed, *args.explain_common)
        return
    if args.checkpoint is None:
        if not (args.row and args.seed and args.builder):
            parser.error("specify --checkpoint for a grid or --row, --seed and --builder for one search")
        run_one(*args.row, args.seed, args.builder)
        return
    args.checkpoint.mkdir(parents=True, exist_ok=True)
    for L, k in ([args.row] if args.row else ROWS):
        for seed in ([args.seed] if args.seed else range(2, 6)):
            for builder in ([args.builder] if args.builder else BUILDERS):
                dest = args.checkpoint / f"L{L:02d}-k{k:02d}-s{seed}-{builder}.log"
                if dest.exists():
                    continue
                # Independent workers publish only complete, deterministic search output.
                with NamedTemporaryFile(mode="w", dir=dest.parent, prefix=dest.stem + ".",
                                        suffix=".partial", delete=False) as stream:
                    subprocess.run([sys.executable, "-IB", __file__, "--row", str(L), str(k),
                                    "--seed", str(seed), "--builder", builder], stdout=stream, check=True)
                Path(stream.name).replace(dest)


if __name__ == "__main__":
    main()
