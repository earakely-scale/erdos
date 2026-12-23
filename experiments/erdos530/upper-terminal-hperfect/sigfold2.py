"""SIGFOLD2 (Erdos #530, BOUND P8i, t-f0618aa37e): the signature count N versus the local
signature multiplicity mu.

SIGFOLD section 5 bounds tau_nhp <= N w* nu_nhp.  SIGFOLD2.md proves (paper proof) that N can be
replaced by a local quantity:

    tau(F) <= sum_sigma w_sigma nu_sigma <= w* (1 + a (mu - 1)) nu(F),

where mu = max over vertices x of the number of signatures having an atom of F through x and
a = max atom size.  It also shows (paper proof, from DENSITY.md) that N itself is unbounded on
terminal outputs: DENSITY's k-pool layout has N = k.

This script checks both statements exactly on DENSITY replays with k = 1..4 pools (N = k,
mu = 1, sum nu_sigma = nu) and on the EP / EP2 hosts of SIGFOLD, where it reports N, mu, a,
sum nu_sigma, nu and asserts the inequality chain.  It imports sigfold.py, ep.py, ep2.py,
density.py, reach_fastrefine.py and census.py unchanged.  Deterministic log on stdout;
timing on stderr; refuses to run without assertions.
"""
from collections import defaultdict
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold                                         # noqa: E402  (sets sys.path)
from sigfold import (ep, census, make_host, WHEEL_EDGES, refine, thresholds,  # noqa: E402
                     witness_from_pair, witness_from_host, sig_fold_cover, A_edges, is_w5)


def analyse(log, name, live, atoms, edge_wit, adjdeg):
    live = sorted(live)
    idx = {x: i for i, x in enumerate(live)}
    classes = defaultdict(list)
    for A in atoms:
        classes[frozenset(edge_wit[e] for e in A_edges(A, edge_wit))].append(A)
    N = len(classes)
    through = defaultdict(set)
    for sig, As in classes.items():
        for A in As:
            for x in A:
                through[x].add(sig)
    mu = max(len(s) for s in through.values())
    a = max(len(A) for A in atoms)
    nu, tau, _, _, _ = ep.solve_pack_cover(len(live), [tuple(idx[x] for x in A) for A in atoms])
    cover, rows = sig_fold_cover(live, atoms, edge_wit)
    assert tau <= len(cover)
    wsig = defaultdict(int)
    for r in rows:
        wsig[tuple(r[0])] = max(wsig[tuple(r[0])], r[6])
    wstar = max(wsig.values())
    sum_nu = 0
    sum_wnu = 0
    for sig in sorted(classes, key=lambda s: sorted(s)):
        As = classes[sig]
        nus, _, _, _, _ = ep.solve_pack_cover(len(live), [tuple(idx[x] for x in A) for A in As])
        sum_nu += nus
        sum_wnu += wsig[tuple(sorted(sig))] * nus
    # SIGFOLD 2.3 with k_(sigma,O) <= nu(F_(sigma,O)):  |cover| <= sum_sigma w_sigma nu_sigma
    assert len(cover) <= sum_wnu
    # the local lemma of SIGFOLD2 section 2
    assert nu <= sum_nu <= (1 + a * (mu - 1)) * nu
    assert sum_wnu <= wstar * sum_nu <= wstar * (1 + a * (mu - 1)) * nu
    log(f"| {name} | {len(live)} | {adjdeg} | {len(atoms)} | {a} | {N} | {mu} | {nu} | {tau} "
        f"| {sum_nu} | {wstar} | {sum_wnu} | {wstar * (1 + a * (mu - 1)) * nu} | {N * wstar * nu} |")
    return N, mu


def density(log, level, pools):
    _, _, _, T4, _ = thresholds(level, "ordinary")
    host, target, _, _, _ = make_host(pools, T4, False, 6, WHEEL_EDGES)
    live, adj, record, edges, origin, _, _ = refine(host, target, level, table="ordinary")
    edge_wit = {}
    for v in live:
        for u in adj[v]:
            if u > v:
                e = frozenset((u, v))
                edge_wit[e] = witness_from_pair(u, v, origin[e][1])
    atoms = []
    for comp in sorted(sorted(c) for c in census.components(set(live), adj)):
        if len(comp) == 1:
            continue
        if all(u in adj[v] for i, v in enumerate(comp) for u in comp[i + 1:]):
            continue
        assert is_w5(comp, adj), comp
        atoms.append(tuple(comp))
    deg = max(len(adj[v]) for v in live)
    N, mu = analyse(log, f"DENSITY L={level} ordinary, {pools} pool{'s' if pools > 1 else ''}",
                    live, atoms, edge_wit, deg)
    assert N == pools and mu == 1


def host(log, name, sites, S, D, atoms_idx):
    adj = ep.host_adj(sites, S, D)
    n = len(sites)
    edge_wit = {}
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u] >> v & 1:
                edge_wit[frozenset((sites[u], sites[v]))] = witness_from_host(sites[u], sites[v], S, D)
    deg = max(bin(adj[u]).count("1") for u in range(n))
    analyse(log, name, sites, [tuple(sites[v] for v in A) for A in atoms_idx], edge_wit, deg)


def main():
    def log(s=""):
        print(s, flush=True)

    log("# SIGFOLD2 (t-f0618aa37e): signature count N vs local signature multiplicity mu")
    log()
    log("Columns: live sites, max degree, atoms, max atom size a, signatures N, local multiplicity mu,")
    log("nu, tau (exact MILP over the family), sum_sigma nu_sigma, w* = max orbit window,")
    log("sum_sigma w_sigma nu_sigma (>= |signature cover| >= tau), the local bound w*(1+a(mu-1))nu,")
    log("and SIGFOLD's product N w* nu.")
    log()
    log("| row | U | Delta | atoms | a | N | mu | nu | tau | sum nu_s | w* | sum w_s nu_s "
        "| w*(1+a(mu-1))nu | N w* nu |")
    log("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for level, pools in ((6, 1), (6, 2), (6, 3), (6, 4), (7, 1), (7, 2)):
        density(log, level, pools)
    from induced import family_b
    for m, cap in ((1, 14), (2, 10)):
        _, S, D = family_b(m)
        sites = list(range(1, max(S) + 3))
        _, allat, _, _ = ep.atoms_of(sites, S, D, cap)
        host(log, f"EP [1,{max(S) + 2}] cap {cap}, all odd-K4 atoms", sites, S, D, allat)
    import ep2
    for k in (3, 5):
        _, _, _, place, paths, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
        ix = {p: i for i, p in enumerate(sites)}
        fam = set()
        for V, Ed in ep2.family(k, k):
            U = {place[v] for v in V}
            for e in Ed:
                u, v = sorted(e)
                U |= set(paths[(u, v)])
            fam.add(tuple(sorted(ix[p] for p in U)))
        host(log, f"EP2 M({k},{k}), family", sites, S, Dl, sorted(fam))
    log()
    log("Asserted on every row: tau <= |signature cover| <= sum w_s nu_s <= w* sum nu_s,")
    log("nu <= sum nu_s <= (1 + a(mu-1)) nu.  DENSITY rows: N = number of pools and mu = 1 (asserted).")


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
