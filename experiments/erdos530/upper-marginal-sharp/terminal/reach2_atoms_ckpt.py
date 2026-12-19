"""reach2_atoms.py with per-atom checkpoints (t-7ed0aa47c4), for job logs whose screen is longer than one session.

Same screens, same order, same text as reach2_atoms.one_log (imported functions; the screen chain below is the same
chain, line for line). The difference: each final graph's refine + atom list, and each atom's screen result, is saved
in CKPT/<log>/ as soon as it is computed, under a key = sha256(job log bytes) + reach2_atoms.source_key() + this
file's sha256 + the unit (final L, table, atom index). A rerun reuses every unit whose key matches and recomputes the
rest, so a log whose screen spans several sessions resumes at its first missing atom. Stale units (other key) are
recomputed, never trusted.

Usage: python3 -B reach2_atoms_ckpt.py [--fast-alpha] CKPT LOG... | selftest   (prints exactly what `reach2_atoms.py 1 LOG...` prints for the same
logs; timings per unit to stderr)
"""
import ast
import hashlib
import json
import os
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
import reach2_atoms as RA
from reach2_atoms import (JOB, FIN, refine, k4_minor_free, apex_bipartite, minimal_screen, clip_screen, lp_screen,
                          screen, minimal_list, LP_TRIES, CLIP_MAX)

if not __debug__: raise RuntimeError("run with assertions enabled")


def alpha_w_fast(A, adj, w):
    """the same number as census.alpha_w(A, adj, w) (maximum weight of a stable set of G[A], w >= 0), by branching on
    a vertex of maximum degree within each connected component, with paths and cycles (max degree <= 2) solved by
    a linear DP. census.alpha_w's bound sum(w) stalls on sparse atoms with ~80 vertices; this one does not.
    Equality with census.alpha_w is tested by `selftest`."""
    A = frozenset(A)
    memo = {}

    def comp_split(X):
        X, out = set(X), []
        while X:
            s = X.pop()
            c, st = {s}, [s]
            while st:
                u = st.pop()
                for z in adj[u]:
                    if z in X:
                        X.discard(z)
                        c.add(z)
                        st.append(z)
            out.append(frozenset(c))
        return out

    def path_dp(order):
        a = b = 0          # best over prefix with last vertex excluded / free
        for v in order:
            a, b = max(a, b), a + w[v]
        return max(a, b)

    def solve(X):
        if X in memo:
            return memo[X]
        if len(X) <= 1:
            r = sum(w[v] for v in X)
        else:
            deg = {v: len(adj[v] & X) for v in X}
            v = max(X, key=lambda u: (deg[u], u))
            if deg[v] <= 2:
                ends = [u for u in X if deg[u] <= 1]
                start = min(ends) if ends else min(X)
                order, prev, cur = [start], None, start
                while True:
                    nxt = [z for z in adj[cur] & X if z != prev and z not in order[-2:]]
                    nxt = [z for z in nxt if z != start or False]
                    if not nxt:
                        break
                    prev, cur = cur, min(nxt)
                    order.append(cur)
                assert len(order) == len(X), (len(order), len(X))
                if ends:
                    r = path_dp(order)
                else:   # cycle: start excluded, or start taken (its two neighbours excluded)
                    r = max(path_dp(order[1:]), w[start] + path_dp(order[2:-1]))
            else:
                r1 = sum(solve(c) for c in comp_split(X - {v}))
                r2 = w[v] + sum(solve(c) for c in comp_split(X - {v} - adj[v]))
                r = max(r1, r2)
        memo[X] = r
        return r

    return sum(solve(c) for c in comp_split(A))


def selftest(trials=3000):
    """alpha_w_fast == census.alpha_w on seeded random graphs (n <= 16, sparse to dense, weights in 0..4)."""
    import random
    rng = random.Random(0)
    for t in range(trials):
        n = rng.randint(1, 16)
        p = rng.choice((0.1, 0.2, 0.3, 0.5))
        adj = {v: set() for v in range(n)}
        for a in range(n):
            for b in range(a + 1, n):
                if rng.random() < p:
                    adj[a].add(b)
                    adj[b].add(a)
        w = {v: rng.randint(0, 4) for v in range(n)}
        A = set(range(n))
        assert alpha_w_fast(A, adj, w) == census.alpha_w(A, adj, w), (t, n, adj, w)
    print(f"selftest: alpha_w_fast == census.alpha_w on {trials} random graphs")


class Store:
    def __init__(self, root, f):
        self.dir = Path(root) / f.name
        self.dir.mkdir(parents=True, exist_ok=True)
        self.key = (hashlib.sha256(f.read_bytes()).hexdigest() + ":" + RA.source_key() + ":"
                    + hashlib.sha256(Path(__file__).read_bytes()).hexdigest())

    def get(self, unit):
        p = self.dir / (unit + ".json")
        if p.exists():
            d = json.loads(p.read_text())
            if d.get("key") == self.key:
                return d["val"]
        return None

    def put(self, unit, val):
        p = self.dir / (unit + ".json")
        tmp = p.with_suffix(".tmp")
        tmp.write_text(json.dumps({"key": self.key, "val": val}))
        os.replace(tmp, p)


def screen_atom(A, H, an, adj, minimal, head, k):
    """(tally key, [lines]) for one open atom: reach2_atoms.one_log's chain for one atom, same strings."""
    Aset = set(A)
    edges = sorted((a, b) for a in A for b in adj[a] & Aset if a < b)
    odd = sorted({len(h) for h in H})
    verdict = screen(edges)
    pre = (f"  atom n={len(A)} e={len(edges)} odd holes={dict(sorted(Counter(len(h) for h in H).items()))} "
           f"longest odd hole={max(odd)} odd antiholes={len(an)} -> ")
    if verdict:
        return verdict.split()[0], [pre + f"h-perfect by {verdict} [paper proof, accepted]"]
    if k4_minor_free(A, adj):
        key, line = "K4FREE", pre + ("h-perfect: no K4 minor, t-perfect by Boulala-Uhry 1979 "
                                     "[literature + exact check of the hypothesis]")
    elif (v := apex_bipartite(A, adj)) is not None:
        key, line = "APEX", pre + (f"h-perfect: G - {v} bipartite, t-perfect by Fonlupt-Uhry 1982 "
                                   "[literature + exact check of the hypothesis]")
    elif (ms := minimal_screen(A, adj, minimal)) and ms[0] == "NONHP":
        _, name, g6, phi, val, alpha = ms
        key, line = "NONHP", pre + (f"NOT h-perfect: induced {name} ({g6}) at {[phi[i] for i in range(len(phi))]}, "
                                    f"check_point w.x={val} > alpha_w={alpha} [exact computation]")
    elif ms:
        key, line = "HPERFECT", pre + "h-perfect: n <= 8 and no induced M1..M26 (REALIZE.md) [exact computation]"
    elif (cs := clip_screen(A, adj)) and cs[0] == "HPERFECT":
        key, line = "CLIP_HPERFECT", pre + "h-perfect: exact clipping, every vertex integral [exact computation]"
    elif cs:
        _, S, xs, w, val, alpha = cs
        key, line = "CLIP_NONHP", pre + (f"NOT h-perfect: exact clipping, full-support vertex on {len(S)} sites {S}, "
                                         f"x=({','.join(map(str, xs))}) w={w} w.x={val} > alpha_w={alpha} "
                                         "[exact computation]")
    elif ls := lp_screen(A, adj, H, f"{head} atom {k}"):
        _, t, w, xs, val, alpha = ls
        key, line = "LP_NONHP", pre + (f"NOT h-perfect: LP weight #{t} w={w} gives vertex x=({','.join(map(str, xs))}), "
                                       f"check_point w.x={val} > alpha_w={alpha} [exact computation]")
    else:
        key, line = "open", pre + f"[open] (no K4-minor-free / apex screen, no LP certificate in {LP_TRIES} weights)"
    return key, [line, f"    sites={A}", f"    edges={edges}"]


def one_log(f, root):
    out, tally = [], Counter()
    st = Store(root, f)
    minimal = minimal_list()
    lines = f.read_text().splitlines()
    assert lines[-1].startswith("end row="), f"unfinished log {f.name}"
    m = JOB.match(lines[0])
    assert m, f.name
    row, L1, table, M, seed = int(m[1]), int(m[2]), m[3], int(m[4]), int(m[5])
    tgt = ast.literal_eval(m[6])
    C2 = ast.literal_eval(next(x for x in lines if x.startswith("  C2="))[5:])
    for x in lines:
        g = FIN.match(x)
        if not g:
            continue
        L, t2 = int(g[1]), g[2]
        unit = f"L{L}_{t2}"
        t0 = time.process_time()
        U, adj, F, E, origin, steps, nq = refine(C2, tgt, L, table=t2)
        assert (nq, len(F), len(U), len(E)) == tuple(int(g[i]) for i in (3, 4, 5, 6)), (f.name, L, t2)
        U = set(U)
        bad = st.get(unit + "_atoms")
        if bad is None:
            bad = []
            for c in census.components(U, adj):
                if len(c) < 2:
                    continue
                for A in census.atoms(c, adj):
                    s, H, an = census.atom_status(A, adj)
                    if not s:
                        bad.append((sorted(A), [sorted(h) for h in H], [sorted(a) for a in an]))
            st.put(unit + "_atoms", bad)
        print(f"time {f.name} {unit} atoms: {time.process_time() - t0:.1f}s", file=sys.stderr, flush=True)
        summary = [(len(A), dict(sorted(Counter(len(h) for h in H).items())), len(an)) for A, H, an in bad]
        assert repr(summary) == g[7], (f.name, L, t2, summary, g[7])
        head = f"M={M} row={row} seed={seed} target={tgt} L1={L1} table1={table} L={L} table2={t2}"
        out.append(f"undecided final graph: {head}: {len(bad)} open atom(s)")
        for k, (A, H, an) in enumerate(bad):
            tally["atoms"] += 1
            r = st.get(f"{unit}_atom{k}")
            if r is None:
                t0 = time.process_time()
                H = [frozenset(h) for h in H]
                an = [frozenset(a) for a in an]
                r = screen_atom(A, H, an, adj, minimal, head, k)
                st.put(f"{unit}_atom{k}", r)
                print(f"time {f.name} {unit} atom {k} (n={len(A)}): {time.process_time() - t0:.1f}s", file=sys.stderr,
                      flush=True)
            tally[r[0]] += 1
            out += r[1]
    return "\n".join(out), tally


def main():
    if sys.argv[1] == "selftest":
        return selftest()
    if sys.argv[1] == "--fast-alpha":   # same output, faster: census.alpha_w (also used by check_point) replaced
        census.alpha_w = alpha_w_fast
        del sys.argv[1]
    root, files = sys.argv[1], [Path(a) for a in sys.argv[2:]]
    order = {"ordinary": 0, "final": 1}
    logs = sorted(files,
                  key=lambda f: (int(f.name.split("_")[0]), int(f.name.split("_")[1]), order[f.stem.split("_")[2]]))
    tally = Counter()
    for f in logs:
        text, t = one_log(f, root)
        if text:
            print(text, flush=True)
        tally.update(t)
    print(f"logs read: {len(logs)}; open atoms: {tally['atoms']}, closed by TWO_LENGTHS: {tally['TWO_LENGTHS']}, "
          f"by SINGLE_PAIR: {tally['SINGLE_PAIR']}, t-perfect by no K4 minor: {tally['K4FREE']}, "
          f"by G - v bipartite: {tally['APEX']}, NOT h-perfect (induced M_i): {tally['NONHP']}, "
          f"h-perfect by REALIZE n <= 8: {tally['HPERFECT']}, by clipping (n <= {CLIP_MAX}): h-perfect "
          f"{tally['CLIP_HPERFECT']}, NOT h-perfect {tally['CLIP_NONHP']}; NOT h-perfect by LP weights: "
          f"{tally['LP_NONHP']}; still open: {tally['open']}")


if __name__ == "__main__":
    main()
