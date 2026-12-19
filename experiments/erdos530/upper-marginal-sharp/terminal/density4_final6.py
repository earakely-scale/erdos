"""DENSITY4 final-table row L=6, k=1 (Erdős #530, BOUND part P6f).

Reuses density4_seeds unchanged: final_probe at level 6 (h=3, layout seed 1) for the given
P = 2^e, then, at the first e whose initial loads pass, density4_seeds.verify, i.e. every
per-order assertion of density4_random.replay under lex, revlex and seed:1-5.

  python3 -IB density4_final6.py > density4_final6.log        # exponents 20 21 22 23
  python3 -IB density4_final6.py E1 [E2 ...]                  # other exponents
  python3 -IB density4_final6.py --k 2 [E1 ...]               # row k=2 (P6h)
"""
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path[:0] = [str(Path(__file__).resolve().parent)]
from density4_seeds import final_probe, verify
from density4_random import make_host, BlockRefiner, initial_loads

LEVEL, K, HH, SEED = 6, 1, 3, 1


def row(level, k, hh, seed, exps):
    """final_probe at each P = 2^e in exps, then verify at the first e with bad_pairs=0.
    Shared with density4_final_k1.py (P6g). Returns False if no exponent passes."""
    final_probe(level=level, k=k, hh=hh, seed=seed, exps=exps)
    for e in exps:
        H = make_host(level, "final", k, hh, 1 << e, seed)
        ref = BlockRefiner(H, level, "final")
        if initial_loads(ref, H)[0]:
            continue
        t0 = time.time()
        print(f"verify P=2^{e} (first exponent with bad_pairs=0):", flush=True)
        t, M, ratio = verify(level, "final", k, H, ref, sys.stdout)
        print(f"  RESULT L={level} final k={k} hh={hh} seed={seed} P=2^{e}: t={t} M={M} "
              f"t/(MV)^(1/3)={ratio:.4f}", flush=True)
        print(f"    verify {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
        return True
    return False


if __name__ == "__main__":
    args = sys.argv[1:]
    if args[:1] == ["--k"]:
        K, args = int(args[1]), args[2:]
    exps = tuple(int(e) for e in args) or (20, 21, 22, 23)
    row(LEVEL, K, HH, SEED, exps)
