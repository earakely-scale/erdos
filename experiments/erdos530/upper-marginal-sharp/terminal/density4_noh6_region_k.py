"""P6μ: the NOH6 region rule (density4_noh6_region.py) at L=6, k=16, seeds 1-10.

Imports the P6ζ checker; adds only the pre-Sidon gap bound g_0 and a summary.
Usage: python3 -IB density4_noh6_region_k.py [workers] [seed ...]
"""
import io
import sys
from contextlib import redirect_stdout
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_mono as mono
import density4_noh6 as noh6
import density4_noh6_region as region

L, K, P = 6, 16, 9216  # P of the nearest density4_random.log row (L=6, k=8)


def gap_bound(host, coords):
    """g_0: P6ζ's least scale clearing the adjacent gaps, with the mark test switched off."""
    with patch.object(region, "mark_differences_unique", lambda *a: True):
        return region.choose_factor(host, coords)


def run(seed):
    with patch.object(noh6, "draw_positions", mono.draw_positions_mid):
        old = noh6.make_host(L, "ordinary", K, 3, P, seed)
    g0 = gap_bound(old, region.region_coordinates(old))
    buf = io.StringIO()
    with redirect_stdout(buf):
        accepted, n, ratio = region.check_row(L, K, P, seed)
    line = buf.getvalue().rstrip("\n")
    g = int(line.split(" g=")[1].split()[0])
    assert 1 <= g0 <= g <= 2 * old["S"] + 1
    # Paper formula: the tightest adjacent gap is helper-helper, (B_3 - B_2) * (S_i + 1) = 10 (S_i + 1).
    S_min = min(D[-1] for D in old["labels"])
    assert g0 == 1 + old["S"] // (10 * (S_min + 1)), (g0, old["S"], S_min)
    return f"{line} g0={g0} S*={old['S']} S_min={S_min} M/M0={float(ratio):.6f}", accepted, n, ratio, g0, g


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    seeds = [int(s) for s in sys.argv[2:]] or list(range(1, 11))
    with Pool(workers) as pool:
        results = pool.map(run, seeds, chunksize=1)
    for line, *_ in results:
        print(line)
    ok = sum(r[1] for r in results)
    print(f"row L={L} k={K} P={P} seeds={seeds[0]}..{seeds[-1]} accepted={ok}/{len(results)} "
          f"pairs={sum(r[2] for r in results)} g0=[{min(r[4] for r in results)},{max(r[4] for r in results)}] "
          f"g=[{min(r[5] for r in results)},{max(r[5] for r in results)}] "
          f"max_M/M0={max(r[3] for r in results)} = {float(max(r[3] for r in results)):.6f}")


if __name__ == "__main__":
    main()
