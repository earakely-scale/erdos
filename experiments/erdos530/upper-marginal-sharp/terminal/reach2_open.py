"""REACH2_OPEN.md (t-7ed0aa47c4): try to decide the atoms that reach2_atoms.py left [open].

Reads the [open] atoms (sites, edges and the final graph's header) from a reach2_atoms-format log (default
reach2_atoms.log) and, for each atom, in this order:
  (ix) LP-separation search with TRIES weights: t = 0 is all ones, then seeded random weights in {0,1,1,2,3}
       (random.Random(f"{header} atom {k} open")). For each w, reach2_atoms.lp_max maximises w.x exactly over
       x >= 0, every maximal-clique row and every odd-hole row of the atom (the same LP as screen (viii)); the
       optimum x is a vertex of that polytope. Two certificates are tried, in this order:
         - w itself, if the optimum beats census.alpha_w (screen (viii) with more weights);
         - if x is fractional, w* = the sum of the rows tight at x (an integer weight): every point of the polytope
           has w*.y <= sum of the tight right-hand sides = w*.x, so if alpha_w* < w*.x the vertex is cut off.
       Each certificate is re-checked by census.check_point (x satisfies every clique and odd-hole row; w.x > alpha_w):
       the atom is NOT h-perfect [exact computation].
Atoms that no weight separates stay [open], with the number of weights tried. Every NOT verdict prints the full input
(header, atom index, sites, edges) and the certificate (w, x) so that a rerun of `check` re-verifies it.

Usage: python3 -B reach2_open.py lp TRIES [LOG] | clip NMAX [LOG [SKIPLOG]] | sub NMAX BUDGET [LOG] | check OPENLOG        (stdlib only; deterministic; timings to stderr)
"""
import ast
import random
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
from reach2_atoms import lp_max

if not __debug__: raise RuntimeError("run with assertions enabled")

HEAD = re.compile(r"^undecided final graph: (.*): \d+ open atom\(s\)$")


def open_atoms(log):
    """[(header, k, pre, sites, edges)] for every [open] atom of a reach2_atoms-format log (k = index in its graph)."""
    lines = Path(log).read_text().splitlines()
    out, head, k = [], None, -1
    for i, line in enumerate(lines):
        m = HEAD.match(line)
        if m:
            head, k = m[1], -1
            continue
        if line.startswith("  atom n="):
            k += 1
            if "[open]" in line:
                assert lines[i + 1].startswith("    sites=") and lines[i + 2].startswith("    edges="), line
                sites = ast.literal_eval(lines[i + 1][10:])
                edges = [tuple(e) for e in ast.literal_eval(lines[i + 2][10:])]
                out.append((head, k, line.split(" -> ")[0].strip(), sites, edges))
    return out


def build(sites, edges):
    adj = {v: set() for v in sites}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def lp_search(A, adj, tries, seed):
    """first certificate (t, how, w, x, val, alpha) among `tries` weights, else None; see module docstring (ix)."""
    A = sorted(A)
    S = census.sub(A, adj)
    st, H, an = census.atom_status(set(A), S)
    assert st is None
    idx = {v: k for k, v in enumerate(A)}
    rows = [[idx[v] for v in sorted(K)] for K in census.max_cliques(A, S) if len(K) >= 2]
    nh = len(H)
    rows += [[idx[v] for v in sorted(h)] for h in H]
    b = [Fraction(1)] * (len(rows) - nh) + [Fraction(len(h) - 1, 2) for h in H]
    rng = random.Random(seed)
    for t in range(tries):
        w = [1] * len(A) if t == 0 else [rng.choice((0, 1, 1, 2, 3)) for _ in A]
        opt, x = lp_max(rows, b, w)
        cands = [("w", w)]
        if any(xj.denominator != 1 for xj in x):
            ws = [0] * len(A)
            for r, rhs in zip(rows, b):
                if sum(x[j] for j in r) == rhs:
                    for j in r:
                        ws[j] += 1
            cands.append(("tight", ws))
        for how, wc in cands:
            wd = dict(zip(A, wc))
            val = sum(wj * xj for wj, xj in zip(wc, x))
            if val > census.alpha_w(A, S, wd):
                v2, alpha = census.check_point(set(A), adj, dict(zip(A, x)), wd)
                return t, how, wc, x, v2, alpha
    return None


def cmd_lp(tries, log):
    t00 = time.process_time()
    atoms = open_atoms(log)
    print(f"reach2_open lp: {len(atoms)} [open] atoms from {Path(log).name}, TRIES={tries}")
    closed = 0
    for head, k, pre, sites, edges in atoms:
        t0 = time.process_time()
        adj = build(sites, edges)
        r = lp_search(sites, adj, tries, f"{head} atom {k} open")
        print(f"{head} atom {k}: {pre}")
        if r:
            closed += 1
            t, how, w, x, val, alpha = r
            print(f"  -> NOT h-perfect: weight #{t} ({how}) w={w} vertex x=({','.join(map(str, x))}), "
                  f"check_point w.x={val} > alpha_w={alpha} [exact computation]")
        else:
            print(f"  -> [open]: no certificate in {tries} weights")
        print(f"    sites={sites}")
        print(f"    edges={[list(e) for e in edges]}", flush=True)
        print(f"time {head} atom {k}: {time.process_time() - t0:.1f}s", file=sys.stderr, flush=True)
    print(f"closed NOT h-perfect: {closed}; still open: {len(atoms) - closed}")
    print(f"time total {time.process_time() - t00:.1f}s", file=sys.stderr)


def decided(openlog):
    """{"header atom k"} of the atoms an earlier reach2_open log decided (NOT h-perfect, h-perfect, or the same sites
    and edges as such an atom)."""
    lines = Path(openlog).read_text().splitlines()
    done, same = set(), {}
    for i, ln in enumerate(lines[:-1]):
        m = re.match(r"^(M=600 .*? atom \d+): atom n=", ln)
        if not m:
            continue
        v = lines[i + 1]
        if "-> NOT h-perfect" in v or "-> h-perfect" in v:
            done.add(m[1])
        elif "-> same sites and edges as " in v:
            same[m[1]] = v.split("-> same sites and edges as ", 1)[1].strip()
    done |= {a for a, b in same.items() if b in done}
    return done


def cmd_clip(nmax, log, skip=None):
    """(v) of reach2_atoms (exact clipping, realize.clip) on the [open] atoms with n <= nmax, CLIP_MAX lifted.
    With SKIPLOG (an earlier reach2_open log), atoms it decided are left out, and an atom with the same sites and edges
    as one already clipped here is only referred to."""
    import reach2_atoms as RA
    RA.CLIP_MAX = nmax
    gone = decided(skip) if skip else set()
    atoms = [a for a in open_atoms(log) if len(a[3]) <= nmax and f"{a[0]} atom {a[1]}" not in gone]
    print(f"reach2_open clip: {len(atoms)} [open] atoms with n <= {nmax} from {Path(log).name}"
          + (f", leaving out {len(gone)} decided in {Path(skip).name}" if skip else ""))
    seen = {}
    for head, k, pre, sites, edges in atoms:
        if skip:
            key = (tuple(sites), tuple(edges))
            if key in seen:
                print(f"{head} atom {k}: {pre}\n  -> same sites and edges as {seen[key]}")
                continue
            seen[key] = f"{head} atom {k}"
        t0 = time.process_time()
        adj = build(sites, edges)
        cs = RA.clip_screen(sites, adj)
        print(f"{head} atom {k}: {pre}")
        if cs[0] == "HPERFECT":
            print("  -> h-perfect: exact clipping, every vertex integral [exact computation]")
        else:
            _, S, xs, w, val, alpha = cs
            print(f"  -> NOT h-perfect: exact clipping, full-support vertex on {len(S)} sites {S}, "
                  f"x=({','.join(map(str, xs))}) w={w} w.x={val} > alpha_w={alpha} [exact computation]")
        print(f"    sites={sites}")
        print(f"    edges={[list(e) for e in edges]}", flush=True)
        print(f"time {head} atom {k}: {time.process_time() - t0:.1f}s", file=sys.stderr, flush=True)


def cmd_sub(nmax, budget, log):
    """(x) hereditary search: for each distinct [open] atom, the induced subgraphs on unions of two, then three, odd
    holes with at most nmax vertices (each vertex set once, in a fixed order), skipping those with no K4 minor or with
    G - v bipartite (t-perfect), are clipped exactly (reach2_atoms.clip_screen, CLIP_MAX lifted to nmax). A
    full-support fractional vertex on an induced subgraph is a certificate for the atom (h-perfection is hereditary;
    realize.certificate re-checks it with census.check_point). `budget` CPU-s per atom; the count tried is printed."""
    import reach2_atoms as RA
    from itertools import combinations
    from refine_sim import k4_minor_free
    RA.CLIP_MAX = nmax
    seen = {}
    for head, k, pre, sites, edges in open_atoms(log):
        key = (tuple(sites), tuple(edges))
        print(f"{head} atom {k}: {pre}")
        if key in seen:
            print(f"  -> same sites and edges as {seen[key]}")
            continue
        seen[key] = f"{head} atom {k}"
        t0 = time.process_time()
        adj = build(sites, edges)
        S = census.sub(sites, adj)
        H = sorted((sorted(h) for h in census.holes(set(sites), S, len(sites)) if len(h) % 2), key=lambda h: (len(h), h))
        H = [frozenset(h) for h in H if len(h) <= nmax]
        done, tried, res, out_of_time = set(), 0, None, False
        for r in (2, 3):
            for hs in combinations(H, r):
                X = frozenset().union(*hs)
                if len(X) > nmax or X in done:
                    continue
                done.add(X)
                if k4_minor_free(X, S) or RA.apex_bipartite(X, S) is not None:
                    continue
                tried += 1
                cs = RA.clip_screen(sorted(X), S)
                if cs[0] == "NONHP":
                    res = cs
                    break
                if time.process_time() - t0 > budget:
                    out_of_time = True
                    break
            if res or out_of_time:
                break
        if res:
            _, Sx, xs, w, val, alpha = res
            print(f"  -> NOT h-perfect: induced subgraph on {len(Sx)} sites {Sx} (union of {r} odd holes), exact "
                  f"clipping: x=({','.join(map(str, xs))}) w={w} w.x={val} > alpha_w={alpha} [exact computation]")
        else:
            why = f"budget {budget} CPU-s reached" if out_of_time else "all such unions tried"
            print(f"  -> [open]: {tried} non-series-parallel, non-apex hole unions (n <= {nmax}) clipped, all "
                  f"h-perfect ({why})")
        print(f"    sites={sites}")
        print(f"    edges={[list(e) for e in edges]}", flush=True)
        print(f"time {head} atom {k}: {time.process_time() - t0:.1f}s", file=sys.stderr, flush=True)


def cmd_check(log):
    """re-verify every NOT certificate in a reach2_open log: rebuild the atom from its sites/edges lines, take the
    induced subgraph on the certificate's sites, and run census.check_point on (x, w) there. h-perfection is
    hereditary (the polytope of G[S] is a face of G's), so a certificate on G[S] proves the atom NOT h-perfect."""
    lines = Path(log).read_text().splitlines()
    n_ok = 0
    for i, ln in enumerate(lines):
        m = re.search(r"-> NOT h-perfect: .*? on \d+ sites (\[[^]]*\]).*?x=\(([^)]*)\) w=(\[[^]]*\])", ln)
        if not m:
            continue
        S = ast.literal_eval(m.group(1)); xs = [Fraction(t) for t in m.group(2).split(",")]
        w = ast.literal_eval(m.group(3))
        j = i + 1
        while not lines[j].lstrip().startswith("edges="):
            j += 1
        edges = ast.literal_eval(lines[j].split("=", 1)[1])
        adj = {v: set() for v in S}
        for a, b in edges:
            if a in adj and b in adj:
                adj[a].add(b); adj[b].add(a)
        val, alpha = census.check_point(set(S), adj, dict(zip(S, xs)), dict(zip(S, w)))
        n_ok += 1
        print(f"ok {lines[i - 1].split(' atom n=')[0].rstrip(':') if ' atom n=' in lines[i - 1] else 'line ' + str(i)}: "
              f"{len(S)} sites, w.x={val} > alpha_w={alpha}")
    print(f"check: {n_ok} certificates re-verified by census.check_point")


if __name__ == "__main__":
    if len(sys.argv) >= 4 and sys.argv[1] == "sub":
        cmd_sub(int(sys.argv[2]), float(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else HERE / "reach2_atoms.log")
    elif len(sys.argv) >= 3 and sys.argv[1] == "clip":
        cmd_clip(int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else HERE / "reach2_atoms.log",
                 sys.argv[4] if len(sys.argv) > 4 else None)
    elif len(sys.argv) >= 3 and sys.argv[1] == "lp":
        cmd_lp(int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else HERE / "reach2_atoms.log")
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        cmd_check(sys.argv[2])
    else:
        raise SystemExit(__doc__)
