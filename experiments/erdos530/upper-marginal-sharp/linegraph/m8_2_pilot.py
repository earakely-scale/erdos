"""Time both accepted whole-box checkers on the same 100 eight-edge rule classes."""
import argparse
from fractions import Fraction
from pathlib import Path
import random
from statistics import mean, stdev
import sys
from time import process_time

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from alpha2 import girth5
from linegraph import enum_star, lg_check


def main(graph_name="H5:m8#2"):
    graph = enum_star.StarEnumerator(graph_name)
    orbit_count, seed = {"H5:m8#1": (2382, 530_801), "H5:m8#2": (996, 530_802)}[graph_name]
    assert len(graph.orbits) == orbit_count
    groups = girth5.split_patterns(graph.m)
    rng = random.Random(seed)
    orbit_ids = sorted(rng.sample(range(len(graph.orbits)), 10))
    totals, enum_times, lg_times, mid_times = [], [], [], []
    if graph_name == "H5:m8#2":
        print(f"seed={seed}; ten uniformly drawn star orbits, ten classes sampled per orbit")
    else:
        print(f"graph={graph_name} orbits={len(graph.orbits)} seed={seed}")
        print("ten uniformly sampled orbits, ten uniformly sampled classes per orbit")
    print("orbit classes enum_cpu_s lg_cpu_s_for_ten midpoint_cpu_s_for_ten")
    for orbit in orbit_ids:
        start = process_time()
        rules = list(graph.rules(orbit))
        enum_times.append(process_time() - start)
        sample = rng.sample(rules, 10)
        totals.append(len(rules))
        a = b = 0.0
        for rule in sample:
            start = process_time()
            slack = lg_check.bern_coeffs(rule.table, graph.m, graph.full, 2)
            _, bad = lg_check.certify(slack, graph.m)
            a += process_time() - start
            assert bad is None
            start = process_time()
            values = girth5.root_values(groups, rule.table)
            bad = girth5.certify(values, Fraction(2), girth5.Statistics(), n=graph.m)
            b += process_time() - start
            assert bad is None
            assert all(x + y == 2 * len(rule.table) for x, y in zip(values, slack, strict=True))
        lg_times.append(a)
        mid_times.append(b)
        print(orbit, len(rules), f"{enum_times[-1]:.3f} {a:.3f} {b:.3f}", flush=True)
    orbits = len(graph.orbits)
    # The with-replacement standard error omits the finite-population correction.
    print(f"projected_classes={orbits*mean(totals):.0f} "
          f"estimated_standard_error={orbits*stdev(totals)/len(totals)**0.5:.0f}")
    print(f"projected_enum_core_hours={orbits*mean(enum_times)/3600:.3f}")
    for name, times in [("lg", lg_times), ("midpoint", mid_times)]:
        hours = orbits * mean(n * t / 10 for n, t in zip(totals, times)) / 3600
        print(f"{name}_seconds_per_class={sum(times)/100:.6f} "
              f"projected_certificate_core_hours={hours:.3f}")
    print("both checkers certified 100/100; all 6561 root coefficients matched for each class; rc=0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", choices=("H5:m8#1", "H5:m8#2"), default="H5:m8#2")
    main(parser.parse_args().graph)
