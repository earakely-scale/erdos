"""Move every wheel–region window above the largest realizable wheel difference.

Run with python3 -IB density4_nwr_cap.py. NWR's original all-delta
measurement runs on the translated pools with its assertions enabled.
"""
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import density4_nwr as nwr
import density4_wr as wr
from density4_steps import host_M


def wheel_span(pool):
    return pool["slot"] * (pool["P"] - 1) + pool["S"]


def translate(pools):
    max_span = max(map(wheel_span, pools))
    shifted = []
    for pool in pools:
        span = wheel_span(pool)
        omega = pool["rho"] + 1 + max(max_span, pool["rho"])
        shift = omega - pool["omega"]
        assert 0 <= shift <= max_span
        wheel = [x + shift for x in pool["wheel"]]
        assert omega - pool["rho"] > max_span
        # Check the mixed difference using actual region sites and *all* slots:
        # p = 0 is the first possible position, even when it was not drawn.
        min_wr = omega + min(pool["D"]) - max(pool["region"])
        assert min_wr > max_span
        assert min(wheel) - max(pool["region"]) > max(max_span, pool["rho"])
        shifted.append(dict(pool, omega=omega, wheel=wheel, width=omega + span))
    return shifted


def run(k, baseline):
    pools, T = wr.layout_greedy(nwr.LEVEL, nwr.TABLE, k, nwr.HH, nwr.P)
    shifted = translate(pools)
    width = max(pl["width"] for pl in pools)
    new_width = max(pl["width"] for pl in shifted)
    assert width <= new_width and 6 * new_width <= 7 * width
    old_M, old_end, _, _ = host_M(pools)
    new_M, new_end, _, _ = host_M(shifted)
    assert old_M <= new_M and 12 * new_M <= 17 * old_M

    V = wr.thresholds(nwr.LEVEL, nwr.TABLE)[4]
    t = sum(len(pl["pos"]) for pl in pools)
    assert t == k * (T - nwr.HH)
    print(f"k={k} Wmax={max(map(wheel_span, pools))} t={t} V={V}")
    print("  shifts:", [q["omega"] - p["omega"] for p, q in zip(pools, shifted)])
    print(f"  max reserved width {width} -> {new_width}; reserved endpoint {old_end} -> {new_end}")
    print(f"  occupied M {old_M} -> {new_M}; "
          f"t/(MV)^(1/3) {t / (old_M * V)**(1/3):.9f} -> {t / (new_M * V)**(1/3):.9f}")
    print("  WR baseline (density4_nwr.log):", baseline)
    print("  shifted layout (all realizable differences):")
    # NWR's run(k) builds the layout internally. Supply the translated copy
    # for this call so the counters, samples and direct-pair checks are NWR's.
    with patch.object(wr, "layout_greedy", return_value=(shifted, T)):
        nwr.run(k)


if __name__ == "__main__":
    baseline_lines = (HERE / "density4_nwr.log").read_text().splitlines()
    for k in nwr.KS:
        baseline, = (line.strip() for line in baseline_lines if line.startswith(f"  k={k}:"))
        run(k, baseline)
