"""P9w (MOBTERM_TAU4.md §4 [open], task t-3328b64fa6), option (b): tau_nhp of the full k=11 Moebius host
G[X] = ep2.embed_mobius(11, 11, 9, 5, 5, 30, 5).  MOBTERM_TAU2 §1 gives tau_nhp <= k-1 = 10.

Same method as mobterm_tau4 (witness search, certification and minimal masks imported from mobterm_tau3/tau4),
with two changes:
  * the exhaustive hitting-set branch and bound is hitbb2.c (C, 128-bit masks, mask-major bitsets): mobterm_tau4.find_hit's branching
    plus two sound prunes (an unhit mask with no allowed site; > depth pairwise-disjoint unhit masks).  It is
    self-tested against brute force (with forbidden/required sites) before the run, and every set it returns is
    re-checked here.
  * the final proof is split by orbits.  The witness family is closed under Aut(H) (all 2k images of each odd K4 are
    added and certified), so the hitting sets are too.  Let O_1..O_m be the Aut-orbits of H-sites, r_i = min O_i.
    If T hits everything and j is the least index with T meeting O_j, some g in Aut maps a site of T in O_j to r_j;
    g(T) hits everything, contains r_j, and misses O_1..O_{j-1} (orbits are Aut-invariant).  So it suffices that
    for each i no set of <= s sites containing r_i and avoiding O_1..O_{i-1} hits all masks.
Deterministic (seed 1); timings on stderr only; refuses to run without assertions.
Run: gcc -O2 -o hitbb2 hitbb2.c && python3 -B mobterm_tau5.py > mobterm_tau5.log
"""
import argparse
import os
import pickle
import random
import subprocess
import sys
import time
from itertools import combinations

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep                                          # noqa: E402
import ep2                                         # noqa: E402
import ep3                                         # noqa: E402
import mobterm_tau3 as t3                          # noqa: E402
import mobterm_tau4 as t4                          # noqa: E402

HITBB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hitbb2")
M64 = (1 << 64) - 1


def hitbb(M, s, forb=0, req=-1):
    """(hitting set or None, nodes): <= s sites, avoiding forb, containing req if req >= 0, meeting every mask."""
    inp = f"{s} {forb >> 64:x} {forb & M64:x} {req} {len(M)}\n" + "".join(f"{m >> 64:x} {m & M64:x}\n" for m in M)
    out = subprocess.run([HITBB], input=inp, capture_output=True, text=True, check=True).stdout.split("\n")
    nodes = int(out[1])
    if out[0] == "NONE":
        return None, nodes
    assert out[0].startswith("HIT")
    T = [int(x) for x in out[0].split()[1:]]
    Tm = sum(1 << v for v in T)
    assert len(T) <= s and all(m & Tm for m in M) and not Tm & forb and (req < 0 or req in T)
    return T, nodes


def selftest():
    rng = random.Random(7)
    for _ in range(400):
        n = rng.randint(4, 10)
        M = [sum(1 << v for v in rng.sample(range(n), rng.randint(1, 4))) for _ in range(rng.randint(1, 9))]
        forb = sum(1 << v for v in range(n) if rng.random() < 0.15)
        req = rng.choice([-1, rng.randrange(n)])
        for s in range(0, 5):
            brute = any(all(m & sum(1 << v for v in T) for m in M) for t in range(s + 1)
                        for T in combinations(range(n), t)
                        if not any(forb >> v & 1 for v in T) and (req < 0 or req in T))
            assert (hitbb(t4.minimal(M), s, forb, req)[0] is not None) == brute
    # 128-bit: high sites
    assert hitbb([1 << 120, 1 << 3 | 1 << 100], 1)[0] is None
    assert sorted(hitbb([1 << 120, 1 << 3 | 1 << 120], 1)[0]) == [120]


def find_hit_orbits(M, s, orbits):
    """A hitting set of <= s sites, or None if none exists (orbit split above; M must be Aut-closed for None)."""
    forb, total = 0, 0
    for o in orbits:
        h, nd = hitbb(M, s, forb, o[0])
        total += nd
        if h is not None:
            return h, total
        forb |= sum(1 << v for v in o)
    return None, total


def run(k, tries, batch, target, checkpoint=False):
    t0 = time.time()
    rng = random.Random(1)
    adjH, idx, closure, place, paths, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    ix = {p: i for i, p in enumerate(sites)}
    hadj = ep.host_adj(sites, S, Dl)
    n = len(sites)
    E = sorted(paths)
    P = {e: [ix[p] for p in paths[e]] for e in E}
    nbrs = [[v for v in range(n) if hadj[u] >> v & 1] for u in range(n)]
    assert all((len(p) - 1) % 2 == 1 and len(p) - 1 >= 3 for p in P.values())
    pe = {frozenset(uv) for p in P.values() for uv in zip(p, p[1:])}
    assert pe == {frozenset((u, v)) for u in range(n) for v in nbrs[u]}
    assert all(len(nbrs[v]) == 2 for p in P.values() for v in p[1:-1])
    assert not any(hadj[u] & hadj[v] for u in range(n) for v in nbrs[u])
    site_of = {v: ix[place[v]] for v in place}
    owner = {g: e for e in E for g in P[e][1:-1]}
    assert len(site_of) + len(owner) == n
    assert sorted(adjH) == list(range(k * k)) and k * k <= 128
    col = {v: (v // k + v % k) % 2 for v in adjH}
    for u in adjH:
        for v in adjH[u]:
            assert (col[u] != col[v]) == (tuple(sorted((u, v))) not in closure)
    auts = t3.automorphisms(adjH, k)
    assert len(auts) == 2 * k
    orbits = sorted({tuple(sorted({g[v] for g in auts})) for v in adjH})
    assert sorted(v for o in orbits for v in o) == sorted(adjH)
    ends = sorted({v for e in closure for v in e})
    print(f"k={k}: G[X]: {n} vertices, {len(E)} routed paths, path lengths >= 3 and odd; H-cycle parity = "
          f"number of closure edges mod 2 (asserted); {len(ends)} closure ends; |Aut| used: {len(auts)}; "
          f"{len(orbits)} Aut-orbits of H-sites, sizes {[len(o) for o in orbits]}")
    print(f"k={k} built {time.time() - t0:.0f}s", file=sys.stderr)
    W, Wh, seen = [], [], set()
    hit, rounds = [], 0
    ck = f"ckpt_k{k}_t{target}_{tries}_{batch}.pkl" if checkpoint else None
    if ck and os.path.exists(ck):
        with open(ck, "rb") as f:
            W, Wh, seen, hit, rounds, st = pickle.load(f)
        rng.setstate(st)
        print(f"resumed after round {rounds} from {ck}", file=sys.stderr)
    while True:
        rounds += 1
        dv = set(hit)
        adj = {v: {u for u in adjH[v] if u not in dv} for v in adjH if v not in dv}
        for _ in range(batch):
            r = t3.find_k4_targeted(adj, ends, tries, rng)
            assert r is not None, f"no odd K4 found avoiding H-vertices {sorted(hit)} in {tries} tries"
            for g in auts:
                Vh = {g[v] for v in r[0]}
                Eh = {frozenset(g[v] for v in e) for e in r[1]}
                U = set()
                for e in E:
                    if frozenset(e) in Eh:
                        U |= set(P[e])
                vs = tuple(sorted(U))
                if vs in seen:
                    continue
                typ, lens, cert = ep3.check_atom_full(sites, S, Dl, vs, hadj, holes_check=False)
                assert cert is not None, f"odd K4 with path lengths {lens} not certified"
                assert cert[3] == cert[4] + 1
                assert {v for v in place if site_of[v] in U} == Vh
                seen.add(vs)
                W.append(frozenset(vs))
                Wh.append((sorted(Vh), sorted(E.index(e) for e in E if frozenset(e) in Eh)))
        h, nodes = find_hit_orbits(t4.minimal([sum(1 << v for v in b) for b, _ in Wh]), target - 1, orbits)
        print(f"round {rounds}: {len(W)} witnesses, hitting set of size <= {target - 1}: "
              f"{sorted(h) if h is not None else None} ({nodes} nodes), {time.time() - t0:.0f}s", file=sys.stderr)
        if ck and h is not None:
            with open(ck + ".tmp", "wb") as f:
                pickle.dump((W, Wh, seen, h, rounds, rng.getstate()), f)
            os.replace(ck + ".tmp", ck)
        if h is None:
            Mr = t4.minimal([sum(1 << v for v in b) for b, _ in Wh])
            for g in auts:   # needed for the orbit split
                assert {sum(1 << g[v] for v in range(k * k) if m >> v & 1) for m in Mr} == set(Mr)
            break
        hit = h
    print(f"  {len(W)} certified non-h-perfect odd-K4 witnesses (w.x = alpha_w + 1 each), {rounds} rounds")
    masks = {v: sum(1 << i for i, w in enumerate(W) if site_of[v] in w) for v in place}
    for g, e in owner.items():
        mg = sum(1 << i for i, w in enumerate(W) if g in w)
        assert mg & ~masks[e[0]] == 0 and mg & ~masks[e[1]] == 0
    M = t4.minimal([sum(1 << v for v in b) for b, _ in Wh])
    Ms = set(M)
    for g in auts:   # the witness family (hence the minimal-mask family) is Aut-closed
        assert {sum(1 << g[v] for v in range(k * k) if m >> v & 1) for m in M} == Ms
    print(f"  {len(M)} inclusion-minimal H-site masks, sizes {min(map(t4.popcount, M))}..{max(map(t4.popcount, M))}"
          f"; mask family asserted Aut-closed")
    forb = 0
    for o in orbits:
        h, nd = hitbb(M, target - 1, forb, o[0])
        assert h is None
        print(f"  orbit case r={o[0]} (orbit size {len(o)}, sites of earlier orbits forbidden): none ({nd} nodes)")
        forb |= sum(1 << v for v in o)
    print(f"  => tau_nhp >= {target} (interior vertices dominated by their path ends, asserted)")
    print(f"  witnesses (H-vertices used; indices of H-edges in sorted(paths)):")
    for i, (b, es) in enumerate(Wh):
        print(f"    W{i}: H-vertices {b} edges {es}")
    print(f"k={k} done {time.time() - t0:.1f}s", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, default=11)
    ap.add_argument("--tries", type=int, default=20000)
    ap.add_argument("--batch", type=int, default=6)
    ap.add_argument("--target", type=int, default=10)
    ap.add_argument("--checkpoint", action="store_true",
                    help="save state after each round and resume from it (same output as a fresh run)")
    a = ap.parse_args()
    if a.k < 3 or a.k % 2 == 0 or a.k > 11:
        ap.error("k must be odd, 3 <= k <= 11 (128-bit masks)")
    if not 1 <= a.target <= a.k - 1:
        ap.error("--target must lie in 1..k-1")
    selftest()
    print("hitbb self-test against brute force on 400 random set systems (forbidden/required sites): ok")
    run(a.k, a.tries, a.batch, a.target, a.checkpoint)


if __name__ == "__main__":
    main()
