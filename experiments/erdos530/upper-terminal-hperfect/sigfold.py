"""SIGFOLD (Erdos #530, BOUND P8b, t-f1749d3c8b): EP's fold cover per (T5) signature class.

Every edge xy of a terminal graph is witnessed (T5) by a step map: a reflection x -> s - x
(R, s) or a translation x -> x +- d (T, d).  An atom A (a connected vertex set, here a minimal
non-h-perfect induced subgraph or an odd-K4 atom) gets the signature sigma(A) = set of the
witnesses chosen for its edges (one canonical witness per edge).  Atoms of one signature lie
in one orbit of the generated group Gamma_sigma, i.e. in {x0 + gZ} u {s1 - x0 + gZ}, where
g = gcd(D_sigma u (Sigma_sigma - Sigma_sigma)).  Inside an orbit the fold f = |x - s1/2|
(or f = x if sigma has no reflection) moves by <= B_sigma along every edge of the atom, and a
window of f-length B_sigma holds <= 4 ceil(B_sigma / g) orbit sites (ceil(...) without
reflections).  The greedy of EP section 2, run per (signature, orbit) on the orbit's sites,
gives the cover; this script runs it, asserts that it hits every atom and that its size is
<= sum k_(sigma,O) w_(sigma,O), and compares it with exact tau, nu (MILP, ep.solve_pack_cover)
and with EP's global fold over all witnessed sums/differences.

Imports ep.py (P8), density.py / reach_fastrefine.py (DENSITY replays) and census.py
unchanged; nothing is copied.  Deterministic log; timings to stderr; refuses to run without
assertions.
"""
from collections import defaultdict
from math import gcd, ceil
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
TERM = HERE.parent / "upper-marginal-sharp" / "terminal"
sys.path[:0] = [str(HERE), str(TERM), str(HERE.parent / "terminal-census")]
import ep                                              # noqa: E402
import census                                          # noqa: E402
from density import make_host, WHEEL_EDGES             # noqa: E402
from reach_fastrefine import refine, thresholds        # noqa: E402


# ----------------------------------------------------------------------------- signatures
def witness_from_pair(x, y, pair):
    """(T5)(b) witness of edge xy from its recorded pair: ('R', s) or ('T', d > 0)."""
    p, q = pair
    if x + y == p + q:
        return ("R", p + q)
    assert abs(x - y) == abs(p - q) > 0, ("no (T5) relation", x, y, pair)
    return ("T", abs(x - y))


def witness_from_host(x, y, S, D):
    """Canonical witness of a host edge: the smallest sum, else the length."""
    if x + y in S:
        return ("R", x + y)
    assert abs(x - y) in D
    return ("T", abs(x - y))


def sig_params(sig):
    """(has_reflection, s1, g, B) for a signature; g = 0 means a single map (no atom possible)."""
    sums = sorted(v for k, v in sig if k == "R")
    diffs = sorted(v for k, v in sig if k == "T")
    g = 0
    for d in diffs:
        g = gcd(g, d)
    for s in sums:
        g = gcd(g, s - sums[0])
    if sums:
        s1 = sums[0]
        B = max(diffs + [s - s1 for s in sums])
        return True, s1, g, B
    return False, None, g, max(diffs)


def orbit_key(x, refl, s1, g):
    if g == 0:
        return (x, s1 - x) if refl else (x,)
    if refl:
        return min(x % g, (s1 - x) % g)
    return x % g


def fold2(x, refl, s1):
    """2 f(x): |2x - s1| with a reflection, 2x without (integers only)."""
    return abs(2 * x - s1) if refl else 2 * x


def sig_fold_cover(live, atoms, edge_wit):
    """Per-(signature, orbit) greedy of EP section 2.  Returns (cover, rows) and asserts the
    edge-move bound, the orbit containment, the window bound, the disjointness of the greedy
    atoms and that every atom is hit."""
    classes = defaultdict(list)
    for A in atoms:
        sig = frozenset(edge_wit[e] for e in A_edges(A, edge_wit))
        classes[sig].append(A)
    cover = set()
    rows = []
    for sig in sorted(classes, key=lambda s: sorted(s)):
        refl, s1, g, B = sig_params(sig)
        assert g > 0, ("atom on a single map", sorted(sig))
        byorb = defaultdict(list)
        for A in classes[sig]:
            keys = {orbit_key(x, refl, s1, g) for x in A}
            assert len(keys) == 1, "atom leaves its Gamma_sigma orbit"
            byorb[keys.pop()].append(A)
            for e in A_edges(A, edge_wit):
                u, v = tuple(e)
                assert abs(fold2(u, refl, s1) - fold2(v, refl, s1)) <= 2 * B
        for key in sorted(byorb):
            orb = [x for x in live if orbit_key(x, refl, s1, g) == key]
            f2 = {x: fold2(x, refl, s1) for x in orb}
            vals = sorted(set(f2.values()))
            w = max(sum(1 for x in orb if r - 2 * B < f2[x] <= r) for r in vals)
            assert w <= (4 if refl else 1) * ceil(B / g)       # window lemma (SIGFOLD.md 2.2)
            left = sorted(byorb[key], key=lambda A: (max(f2[x] for x in A), A))
            chosen, cov = [], set()
            while left:
                A = left[0]
                r = max(f2[x] for x in A)
                win = {x for x in orb if r - 2 * B < f2[x] <= r}
                chosen.append(A)
                cov |= win
                left = [C for C in left if not set(C) & win]
                assert all(min(f2[x] for x in C) > r for C in left)
            for i, A in enumerate(chosen):
                assert all(not set(A) & set(C) for C in chosen[:i])
            assert all(set(A) & cov for A in byorb[key])
            assert len(cov) <= len(chosen) * w
            cover |= cov
            rows.append((sorted(sig), g, B, key, len(byorb[key]), len(chosen), w, len(cov)))
    assert all(set(A) & cover for A in atoms)
    return cover, rows


def A_edges(A, edge_wit):
    As = set(A)
    return [e for e in edge_wit if e <= As]


def global_fold(live, atoms, edge_wit):
    """EP section 2 with every witnessed sum and difference: (B, w, cover size)."""
    sig = frozenset(edge_wit.values())
    refl, s1, g, B = sig_params(sig)
    f2 = {x: fold2(x, refl, s1) for x in live}
    for e in edge_wit:
        u, v = tuple(e)
        assert abs(f2[u] - f2[v]) <= 2 * B
    w = max(sum(1 for x in live if r - 2 * B < f2[x] <= r) for r in set(f2.values()))
    left = sorted(atoms, key=lambda A: (max(f2[x] for x in A), A))
    k, cov = 0, set()
    while left:
        r = max(f2[x] for x in left[0])
        win = {x for x in live if r - 2 * B < f2[x] <= r}
        k += 1
        cov |= win
        left = [C for C in left if not set(C) & win]
    assert all(set(A) & cov for A in atoms)
    return B, w, len(cov), k


# ----------------------------------------------------------------------------- DENSITY replays
def is_w5(comp, adj):
    if len(comp) != 6:
        return False
    deg = sorted(len(adj[v] & set(comp)) for v in comp)
    if deg != [3, 3, 3, 3, 3, 5]:
        return False
    hub = next(v for v in comp if len(adj[v] & set(comp)) == 5)
    rim = [v for v in comp if v != hub]
    # rim is a 5-cycle: connected, 2-regular on 5 vertices
    seen, stack = {rim[0]}, [rim[0]]
    while stack:
        v = stack.pop()
        for u in adj[v] & set(rim):
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return len(seen) == 5


def density_row(log, level, table, pools, with_helpers):
    _, _, _, T4, _ = thresholds(level, table)
    copies = T4 - 1 if with_helpers else T4
    host, target, _, _, _ = make_host(pools, copies, with_helpers, 6, WHEEL_EDGES)
    live, adj, record, edges, origin, _, _ = refine(host, target, level, table=table)
    live = sorted(live)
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
        clique = all(u in adj[v] for i, v in enumerate(comp) for u in comp[i + 1:])
        if clique:
            continue
        # every non-clique component is an odd wheel W5, which is minimally non-h-perfect
        assert is_w5(comp, adj), comp
        atoms.append(tuple(comp))
    idx = {x: i for i, x in enumerate(live)}
    nu, tau, tauf, _, _ = ep.solve_pack_cover(len(live), [tuple(idx[x] for x in A) for A in atoms])
    cover, rows = sig_fold_cover(live, atoms, edge_wit)
    Bg, wg, cg, kg = global_fold(live, atoms, edge_wit)
    nsig = len({tuple(r[0]) for r in rows})
    maxBg = max(r[2] // r[1] for r in rows)
    maxw = max(r[6] for r in rows)
    bound = sum(r[5] * r[6] for r in rows)
    log(f"| L={level} {table}, {pools} pool{'s' if pools > 1 else ''}, "
        f"{'helpers' if with_helpers else 'no helpers'} | {len(live)} | {len(atoms)} | {nu} | {tau} "
        f"| {nsig} | {maxBg} | {maxw} | {len(cover)} | {bound} | {Bg} | {wg} | {cg} |")
    return rows


def host_row(log, name, sites, S, D, atoms_idx):
    """A sum/length host (EP, EP2): canonical witness per edge, atoms given as site indices."""
    adj = ep.host_adj(sites, S, D)
    n = len(sites)
    edge_wit = {}
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u] >> v & 1:
                edge_wit[frozenset((sites[u], sites[v]))] = witness_from_host(sites[u], sites[v], S, D)
    atoms = [tuple(sites[v] for v in A) for A in atoms_idx]
    nu, tau, tauf, _, _ = ep.solve_pack_cover(n, atoms_idx)
    cover, rows = sig_fold_cover(sorted(sites), atoms, edge_wit)
    Bg, wg, cg, kg = global_fold(sorted(sites), atoms, edge_wit)
    nsig = len({tuple(r[0]) for r in rows})
    gs = sorted({r[1] for r in rows})
    maxBg = max(r[2] // r[1] for r in rows)
    maxw = max(r[6] for r in rows)
    bound = sum(r[5] * r[6] for r in rows)
    assert tau <= len(cover) <= bound
    log(f"| {name} | {n} | {len(atoms)} | {nu} | {tau} | {nsig} | {gs} | {maxBg} | {maxw} "
        f"| {len(cover)} | {bound} | {Bg} | {wg} | {cg} |")


def main():
    out = []

    def log(s=""):
        print(s, flush=True)
        out.append(s)

    log("# SIGFOLD (t-f1749d3c8b): signature fold cover on terminal-graph replays")
    log()
    log("## Part 1: DENSITY replays (atoms = the W5 components, asserted)")
    log("| replay | U | atoms | nu | tau | signatures | max B_s/g_s | max w_(s,O) | sig cover "
        "| sum k*w | global B | global w | global cover |")
    log("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for level, table, pools, helpers in ((6, "ordinary", 1, False), (7, "ordinary", 1, False),
                                         (6, "ordinary", 2, False), (6, "ordinary", 1, True),
                                         (7, "ordinary", 1, True)):
        density_row(log, level, table, pools, helpers)
    log()
    log("## Part 2: EP hosts (odd-K4 atoms up to the cap, ep.atoms_of) and EP2 Moebius hosts (ep2 family)")
    log("| host | n | atoms | nu | tau | signatures | g values | max B_s/g_s | max w_(s,O) | sig cover "
        "| sum k*w | global B | global w | global cover |")
    log("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    from induced import family_b
    for m, cap in ((1, 14), (2, 10)):
        _, S, D = family_b(m)
        sites = list(range(1, max(S) + 3))
        _, allat, tf, _ = ep.atoms_of(sites, S, D, cap)
        host_row(log, f"EP [1,{max(S) + 2}] S={S} D={D} cap {cap}, all atoms", sites, S, D, allat)
    import ep2
    for k in (3, 5, 7):
        _, _, _, place, paths, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
        ix = {p: i for i, p in enumerate(sites)}
        fam = set()
        for V, Ed in ep2.family(k, k):
            U = {place[v] for v in V}
            for e in Ed:
                u, v = sorted(e)
                U |= set(paths[(u, v)])
            fam.add(tuple(sorted(ix[p] for p in U)))
        host_row(log, f"EP2 M({k},{k}) S={S} D={Dl}, family", sites, S, Dl, sorted(fam))
    log()
    log("Every row: every atom is hit by the signature cover, |sig cover| <= sum k*w (asserted per orbit),")
    log("tau <= |sig cover| (asserted in Part 2); every edge moves its class's fold by <= B_s (asserted).")
    return out


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
