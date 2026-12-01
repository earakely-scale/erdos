"""Generate the full CSV or the compact tables in tables.txt."""
import argparse
import csv
import sys
from collections import defaultdict
from fractions import Fraction

import numpy as np

from constructions import (
    PUBLISHED, bose, erdos_turan, optimal_rulers, positive_differences, ruzsa, singer,
)
from measure import Ramp, TrackC, measure, projected_endpoint_counts

PRIMES = (11, 17, 23, 31, 47, 67, 97, 137, 193, 269, 379, 509)
FAMILIES = (singer, bose, ruzsa, erdos_turan)


def self_check():
    for n in (7, 37, 503):
        marks = np.array([0, 1, 4, 6])
        for cls in (TrackC, Ramp):
            cert = cls(n)
            h = cert.h
            coeff = (np.arange(1, h+1) if cls is Ramp
                     else np.repeat(cert.kernel, cert.block))
            q = cert.table(n)
            indicator = np.zeros(n, dtype=np.int64)
            indicator[marks] = 1
            assert np.array_equal(cert.smooth(marks, n), np.convolve(indicator, coeff))
            assert np.array_equal(cert.cover(q), np.correlate(q, coeff, mode="valid"))
            shifts = np.arange(h)
            assert np.array_equal(cert.correlation(shifts),
                                  np.correlate(coeff, coeff, mode="full")[h-1:])
            if cls is Ramp:
                # A separately computed sum verifies the prefix inversion
                # when its target really is an integer smoothing of marks.
                u = cert.smooth(marks, n)
                width = min(h, n//2)
                t = cert.p_den * cert.q_den
                left, right = projected_endpoint_counts(u, t, 1, cert, width)
                assert (left, right) == (int(np.sum(marks >= n-width)),
                                         int(np.sum(marks < width)))
                assert isinstance(left, Fraction)
            measure(cert, marks, n, positive_differences(marks))

    try:
        positive_differences([0, 1, 2])
    except AssertionError:
        pass
    else:
        raise AssertionError("duplicate-difference control failed")


def cases():
    for p in PRIMES:
        for construction in FAMILIES:
            n, full = construction(p)
            positive_differences(full, n)
            for mode, length in (("full", n), ("trim", n-round(n**0.75)), ("75%", 3*n//4)):
                marks = [x for x in full if x < length]
                yield construction.__name__, mode, p, length, marks, n
    for n, marks in optimal_rulers(10):
        yield "ruler", "searched", len(marks), n, marks, None
    for marks in PUBLISHED:
        yield "ruler", "published", len(marks), marks[-1]+1, marks, None


def rows():
    for family, mode, parameter, n, marks, modulus in cases():
        differences = positive_differences(marks)
        for cls in (TrackC, Ramp):
            cert = cls(n)
            yield dict(family=family, mode=mode, parameter=parameter, n=n,
                       modulus=modulus or n, certificate=cert.name,
                       **measure(cert, marks, n, differences, modulus))


def summary(data):
    groups = defaultdict(list)
    for row in data:
        groups[row["family"], row["mode"], row["certificate"]].append(row)
    print("Largest-prime instances. Densities are relative to k/N.")
    print("family        mode  cert       N       k     H      c-k        V      Delta   phi  "
          "used<=H/2   left   mid  right")
    for row in data:
        if row["family"] != "ruler" and row["parameter"] == PRIMES[-1]:
            print("{family:13} {mode:5} {certificate:4} {n:8d} {k:5d} {h:5d} "
                  "{cover_slack:9.2e} {V:9.1f} {delta:7.4f} {phi:6.3f} "
                  "{used_close:10.3f} {left_density:6.3f} {middle_density:6.3f} "
                  "{right_density:6.3f}".format(**row))
    print()
    print("Log-log least-squares slopes over the six largest primes in each series")
    print("family        mode  cert  slope(V) slope(Delta)  phi range       (c-k)/N^.25 range")
    for (family, mode, name), group in groups.items():
        if family == "ruler":
            continue
        tail = group[-6:]
        log_n = np.log([r["n"] for r in tail])
        slopes = []
        for metric in ("V", "delta"):
            slope, _ = np.polyfit(log_n, np.log([r[metric] for r in tail]), 1)
            slopes.append(slope)
        phi = [r["phi"] for r in tail]
        cover = [r["cover_slack"]/r["n"]**0.25 for r in tail]
        print(f"{family:13} {mode:5} {name:4} {slopes[0]:9.3f} {slopes[1]:12.3f} "
              f"{min(phi):7.3f}–{max(phi):5.3f}      {min(cover):.2e}–{max(cover):.2e}")
    print()
    print("Optimal rulers. H(C) is capped to separate the two nonconstant shoulders.")
    print("k  mode        N    H(C)   c-k(C)    V(C)   Delta(C)  phi(C)  "
          "H(ramp) c-k(ramp) V(ramp) Delta(ramp) phi(ramp)")
    rulers = [row for row in data if row["family"] == "ruler"]
    for c, ramp in zip(rulers[::2], rulers[1::2]):
        print("{k:2d} {mode:9} {n:4d} {h:6d} {cover_slack:8.4f} {V:7.2f} "
              "{delta:9.5f} {phi:7.3f} ".format(**c)
              + "{h:7d} {cover_slack:9.2e} {V:7.2f} {delta:11.5f} {phi:9.3f}".format(**ramp))
    print()
    ramp_rows = [row for row in data if row["certificate"] == "ramp"]
    large = [row for row in ramp_rows if row["width"] > 1]
    print(f"Real capacity tests passed: {len(data)} certificate rows.")
    print(f"Ramp equality projection rejected: {sum(r['proxy_rejected'] for r in ramp_rows)}"
          f"/{len(ramp_rows)} rows, including "
          f"{sum(r['proxy_rejected'] for r in large)}/{len(large)} with J > 1.")
    print("Largest-prime full periods. Actual and projected counts in width J at the two ends.")
    print("family        J  actual L/R  projected L/R    projected pair excess")
    for row in ramp_rows:
        if row["mode"] == "full" and row["parameter"] == PRIMES[-1]:
            print("{family:13} {width:3d} {narrow_left:4d}/{narrow_right:<4d} "
                  "{projected_left:8.3f}/{projected_right:<8.3f} {proxy_gap:10.3f}".format(**row))
    print()
    print("Largest-prime ramp wrap test for endpoint bands of width floor(H/16).")
    print("family        mode   width   cross pairs   short complements used   wrap Delta*N^.25")
    for row in ramp_rows:
        if row["parameter"] == PRIMES[-1] and row["wrap_pairs"] != "":
            print("{family:13} {mode:5} {wrap_width:6d} {wrap_pairs:11d} "
                  "{wrap_overlap:23d} {wrap_delta_scaled:19.6f}".format(**row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="output all rows in CSV format")
    args = parser.parse_args()
    self_check()
    data = list(rows())
    if args.csv:
        writer = csv.DictWriter(sys.stdout, fieldnames=list(data[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)
    else:
        summary(data)


if __name__ == "__main__":
    main()
