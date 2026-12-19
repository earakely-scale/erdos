"""DENSITY4 final-table rows at k=1 for other layout seeds and levels (Erdős #530, BOUND part P6g).

Runs density4_final6.row (P6f's driver, imported, not copied) with the level, the layout seed
and the exponents as arguments: density4_seeds.final_probe at each P = 2^e, then
density4_seeds.verify (every per-order assertion of density4_random.replay under lex, revlex
and seed:1-5) at the first e with bad_pairs=0.

  python3 -IB density4_final_k1.py row L SEED E1 [E2 ...]   # e.g. row 6 2 20 21 22 23
  python3 -IB density4_final_k1.py measure L SEED E         # build + initial loads only (cost probe)
"""
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path[:0] = [str(Path(__file__).resolve().parent)]
import density4_final6 as final6
from density4_random import make_host, BlockRefiner, initial_loads, thresholds

K, HH = 1, 3


def row(level, seed, exps):
    if not final6.row(level, K, HH, seed, exps):
        print(f"  no exponent in {list(exps)} has bad_pairs=0", flush=True)


def measure(level, seed, e):
    T1 = thresholds(level, "final")[0]
    T, V = thresholds(level, "final")[3:]
    t0 = time.time()
    H = make_host(level, "final", K, HH, 1 << e, seed)
    tb = time.time() - t0
    ref = BlockRefiner(H, level, "final")
    tr = time.time() - t0
    bad, mx = initial_loads(ref, H)
    tl = time.time() - t0
    print(f"measure L={level} k={K} hh={HH} seed={seed} T1={T1} T={T} V={V} w={T - HH} P=2^{e}: "
          f"|U|={len(H['host'])} four-sets={len(ref.quads)} bad_pairs={len(bad)} "
          f"max_loads={dict(sorted(mx.items()))}", flush=True)
    print(f"    make_host {tb:.0f}s, +refiner {tr:.0f}s, +loads {tl:.0f}s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    mode, level, seed, *exps = sys.argv[1:]
    if mode == "row":
        row(int(level), int(seed), tuple(int(e) for e in exps))
    elif mode == "measure":
        (e,) = exps
        measure(int(level), int(seed), int(e))
    else:
        raise SystemExit(__doc__)
