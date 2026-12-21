"""Layout B with the SAME primes assigned to the rulers in a seeded random order
(Erdős #530, BOUND part P6ρ2, option (c); DENSITY4_CSTAR_B.md §3).

Layout B gives ruler j the j-th prime above 2S (identity order). Here ruler j gets prime
sigma_{pi(j)} for a seeded uniform permutation pi (random.Random(f"perm{seed}").shuffle);
the slot set is unchanged (M changes by at most sigma_max/sigma_min, DENSITY4_CSTAR_B Prop. 5). For each k and seed the script
prints the Delta = 1 band maximum of c (and H), and, for k in KC and seeds CSEEDS, the exact c*
at P = sigma_min (t = 1) via density4_cstar_b.run_row. The identity order (seed 0) is printed first; its rows
must agree with density4_cstar_b.log / density4_hfree_k.log (band maxH asserted).
Run: python3 -IB density4_cstar_b_perm.py > density4_cstar_b_perm.log   (times to stderr)
"""
from pathlib import Path
from math import factorial
import random
import resource
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from density4_rulers import greedy, check  # noqa: E402
from density4_hfree import layout, direct  # noqa: E402
from density4_cstar_b import run_row  # noqa: E402

KBAND = [8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]
HFREE_K_BAND = {8: 7, 16: 7, 24: 8, 32: 10, 48: 15, 64: 15, 96: 26, 128: 16,
                192: 17, 256: 22, 384: 20, 512: 15}       # band maxH in density4_hfree_k.log
KC = [8, 16, 24, 32, 48, 64, 96, 128]
SEEDS = [0, 1, 2, 3]                                       # 0 = identity (layout B itself)
CSEEDS = [1, 2]              # c* rows; the identity's c* is in density4_cstar_b.log


def permuted(rulers, seed):
    pools = layout(rulers, "B")
    if seed:
        sig = [p["sig"] for p in pools]
        random.Random(f"perm{seed}").shuffle(sig)
        for p, s in zip(pools, sig):
            assert s >= 2 * p["S"] + 1
            p["sig"] = s
    return pools


def mbound(k, P):
    """Least m with m! > 31kP (Prop. 4 of DENSITY4_CSTAR_B.md): some assignment has
    c* <= t + m when P <= sigma_min^t."""
    m = 1
    while factorial(m) <= 31 * k * P:
        m += 1
    return m


def band(pools):
    """Delta = 1 entries: max c and max H over (j, e), delta = sigma_j + e; exact via direct()."""
    bc, bh, argc, tot, n = -1, -1, None, 0, 0
    for j, p in enumerate(pools):
        for e in p["E"]:
            d = p["sig"] + e
            H, c, _ = direct(pools, j, d)
            bh = max(bh, H)
            tot += c
            n += 1
            if c > bc:
                bc, argc = c, (j + 1, e, d)
    return bc, bh, argc, tot / n


def main():
    T0 = time.time()
    allr = list(greedy(max(KBAND)))
    check(allr)
    print("# layout B primes, ruler j -> sigma_{pi(j)}; seed 0 = identity (layout B)")
    print("# Delta = 1 band: max c, max H, mean c over the 31k band entries (exact, density4_hfree.direct)")
    for k in KBAND:
        out = []
        for s in SEEDS:
            pools = permuted(allr[:k], s)
            bc, bh, arg, mean = band(pools)
            if s == 0:
                assert bh == HFREE_K_BAND[k], (k, bh)
            else:          # Cor. 3': each random seed is a witness of band mean c <= 2
                assert mean <= 2, (k, s, mean)
            out.append(f"seed{s}: c={bc} H={bh} meanc={mean:.3f}")
        print(f"band k={k:3d} " + "  ".join(out), flush=True)
        sys.stderr.write(f"band k={k} {time.time() - T0:.1f}s\n")
    print("# exact c* at P = sigma_min (t = 1), every realizable (j, e, Delta)")
    rng = random.Random("density4_cstar_b_perm")
    for k in KC:
        out = []
        for s in CSEEDS:
            pools = permuted(allr[:k], s)
            P = min(p["sig"] for p in pools)
            t0 = time.time()
            r = run_row(pools, P, rng)
            out.append(f"seed{s}: c*={r['cstar']} maxH={r['maxH']}")
            assert r["cstar"] <= 1 + mbound(k, P), (k, s, r["cstar"])
            sys.stderr.write(f"k={k} seed={s} P={P} {time.time() - t0:.1f}s "
                             f"maxRSS={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6:.2f}GB\n")
        print(f"t=1 k={k:3d} P={P} Prop.4 bound t+m={1 + mbound(k, P)} " + "  ".join(out), flush=True)
    sys.stderr.write(f"total {time.time() - T0:.1f}s\n")


if __name__ == "__main__":
    main()
