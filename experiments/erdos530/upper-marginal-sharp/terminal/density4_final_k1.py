"""DENSITY4 final-table rows for other layout seeds and levels (Erdős #530, BOUND part P6g).

Runs density4_final6.row (P6f's driver, imported, not copied) with the level, the layout seed
and the exponents as arguments: density4_seeds.final_probe at each P = 2^e, then
density4_seeds.verify (every per-order assertion of density4_random.replay under lex, revlex
and seed:1-5) at the first e with bad_pairs=0.

  python3 -IB density4_final_k1.py row L SEED E1 [E2 ...]   # e.g. row 6 2 20 21 22 23
  python3 -IB density4_final_k1.py measure L SEED E         # build + initial loads only (cost probe)
  python3 -IB density4_final_k1.py --k 2 row 6 2 20 21 22 23
  python3 -IB density4_final_k1.py rowP L SEED P1 [P2 ...]  # P passed directly, any integer (P6ω)

rowP prints the same lines as `row` (density4_seeds.final_probe's probe line and, where the loads
pass, its lex line; then density4_seeds.verify at the smallest passing P), with P as an integer.
"""
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path[:0] = [str(Path(__file__).resolve().parent)]
import density4_final6 as final6
from collections import Counter
from density4_random import make_host, BlockRefiner, initial_loads, thresholds
from density4_seeds import verify
from density2_ties import wheel_cert_ok, end_stats

K, HH = 1, 3


def row(level, seed, exps, k=K):
    if not final6.row(level, k, HH, seed, exps):
        print(f"  no exponent in {list(exps)} has bad_pairs=0", flush=True)


def measure(level, seed, e, k=K):
    T1 = thresholds(level, "final")[0]
    T, V = thresholds(level, "final")[3:]
    t0 = time.time()
    H = make_host(level, "final", k, HH, 1 << e, seed)
    tb = time.time() - t0
    ref = BlockRefiner(H, level, "final")
    tr = time.time() - t0
    bad, mx = initial_loads(ref, H)
    tl = time.time() - t0
    print(f"measure L={level} k={k} hh={HH} seed={seed} T1={T1} T={T} V={V} w={T - HH} P=2^{e}: "
          f"|U|={len(H['host'])} four-sets={len(ref.quads)} bad_pairs={len(bad)} "
          f"max_loads={dict(sorted(mx.items()))}", flush=True)
    print(f"    make_host {tb:.0f}s, +refiner {tr:.0f}s, +loads {tl:.0f}s", file=sys.stderr, flush=True)


def rowP(level, seed, Ps, k=K):
    """final_probe + verify as in density4_final6.row, but at integer P (not only 2^e) (P6ω).
    Probes every P in Ps in the given order; verifies at the smallest P whose loads pass."""
    T1 = thresholds(level, "final")[0]
    T, V = thresholds(level, "final")[3:]
    print(f"final-table probe L={level} k={k} hh={HH} seed={seed}: T1={T1} T={T} V={V} w={T - HH}", flush=True)
    best = None
    for P in Ps:
        t0 = time.time()
        H = make_host(level, "final", k, HH, P, seed)
        ref = BlockRefiner(H, level, "final")
        bad, mx = initial_loads(ref, H)
        print(f"  P={P}: |U|={len(H['host'])} four-sets={len(ref.quads)} bad_pairs={len(bad)} "
              f"max_loads={dict(sorted(mx.items()))}", flush=True)
        print(f"    P={P} build+loads {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
        if bad:
            continue
        t0 = time.time()
        res = ref.run("lex")
        ef, maxv, V = end_stats(res, level, "final")
        rules = Counter(r[0] for r in res["trace"])
        hubs = {r[5] for r in H["rows"]}
        rims = {v for r in H["rows"] for v in r[:5]}
        r1 = [r[1] for r in res["trace"] if r[0] == 1]
        q4 = {r[1] for r in res["trace"] if r[0] == 4}
        intact = sum(wheel_cert_ok([r], res["adj"]) for r in H["rows"])
        hub_alive = sum(r[5] in res["U"] for r in H["rows"])
        print(f"    lex: rule counts {dict(sorted(rules.items()))}; rule-4 queries = marks: {q4 == set(H['marks'])}; "
              f"rule-1 queries on hubs {sum(v in hubs for v in r1)}, on rims {sum(v in rims for v in r1)}, "
              f"other {sum(v not in hubs and v not in rims for v in r1)}; hubs alive {hub_alive}/{len(H['rows'])}; "
              f"wheels certified {intact}/{len(H['rows'])}; max end vertex load {maxv} (V={V}); edge_free={ef}",
              flush=True)
        print(f"    P={P} lex {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
        if best is None or P < best[0]:
            best = (P, H, ref)          # keep only the smallest passing host (memory)
        del H, ref
    if best is None:
        print(f"  no P in {list(Ps)} has bad_pairs=0", flush=True)
        return
    P, H, ref = best
    best = None
    t0 = time.time()
    print(f"verify P={P} (smallest P with bad_pairs=0):", flush=True)
    t, M, ratio = verify(level, "final", k, H, ref, sys.stdout)
    print(f"  RESULT L={level} final k={k} hh={HH} seed={seed} P={P}: t={t} M={M} "
          f"t/(MV)^(1/3)={ratio:.4f}", flush=True)
    print(f"    verify {time.time() - t0:.0f}s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    args = sys.argv[1:]
    k = K
    if args[:1] == ["--k"]:
        k, args = int(args[1]), args[2:]
    mode, level, seed, *exps = args
    if mode == "row":
        row(int(level), int(seed), tuple(int(e) for e in exps), k)
    elif mode == "measure":
        (e,) = exps
        measure(int(level), int(seed), int(e), k)
    elif mode == "rowP":
        rowP(int(level), int(seed), tuple(int(P) for P in exps), k)
    else:
        raise SystemExit(__doc__)
