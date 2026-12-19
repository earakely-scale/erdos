"""Screen the atoms that census.hperfect_report leaves undecided in the REACH2 sweep (reach2_runs/*.log).

For every final graph whose verdict is 'undecided', the final refinement is rerun from the C2 and target printed in
the job log (reach_fastrefine.refine, unchanged; |F|, |U|, |E|, the four-set count and the open-atom summary are
asserted equal to the log). Each open atom (census.atoms piece that is neither perfect nor a single odd hole) is then
screened by two accepted label-free theorems:
  (i)  TWO_LENGTHS.md: if its edges take at most 2 distinct values of |u - v|, it is h-perfect;
  (ii) SINGLE_PAIR.md: if one (s, d), d > 0, has u + v = s or |u - v| = d on every edge, it is h-perfect.
Atoms passing neither are then matched against the 26 minimal non-h-perfect graphs on <= 8 vertices of REALIZE.md
(read with their certificates from realize.log):
  (iii) if the atom contains one of them as an induced subgraph, its certificate (x, w), moved onto the copy and zero
        elsewhere, is re-checked exactly on the induced copy by census.check_point (w.x and alpha_w are the same
        numbers as on the whole atom; h-perfection is hereditary): the atom is NOT h-perfect;
  (iv)  if the atom has <= 8 vertices and contains none of them, it is h-perfect (REALIZE.md part 1: every
        non-h-perfect graph contains a minimal one as an induced subgraph, and the list is complete for n <= 8).
  (v)   otherwise, if the atom has <= CLIP_MAX vertices, the unit cube is clipped exactly by its clique and odd-hole
        rows (realize.clip, REALIZE.md part 1). If every vertex is integral the atom is h-perfect. Otherwise a
        fractional vertex of least support S gives a full-support vertex of H(G[S]) (REALIZE.md, Certificates), and
        realize.certificate re-checks (x, w) on G[S] with census.check_point: the atom is NOT h-perfect.
Two t-perfection theorems from the literature come next (t-perfect => h-perfect: an odd cycle with a chord splits at it
into an odd cycle C' and an even cycle C'', and x(C) <= (|C'| - 1)/2 + (|C''| - 2)/2 = (|C| - 1)/2 by the edge
inequalities on the interior path of C''; inducting down leaves triangles, i.e. clique rows, and odd holes):
  (vi)   no K4 minor (series-parallel; refine_sim.k4_minor_free) => t-perfect [Boulala-Uhry 1979];
  (vii)  G - v bipartite for some v => t-perfect [Fonlupt-Uhry 1982].
The last screen only finds obstructions:
  (viii) LP_TRIES weights w (first all ones, then seeded random in {0,1,1,2,3}): maximise w.x exactly (Fractions,
         Bland's rule) over x >= 0, every maximal-clique row and every odd-hole row of the atom. If the optimum exceeds
         census.alpha_w, the optimal vertex x is re-checked by census.check_point: the atom is NOT h-perfect.
By clique-sum gluing (SINGLE_PAIR.md, "Componentwise bound") a final graph whose open atoms all pass (i), (ii), (iv),
(v), (vi) or (vii) is h-perfect. Atoms passing no screen are printed in full (sites, edges) and stay [open].

Usage: python3 -B reach2_atoms.py [WORKERS] > reach2_atoms.log   (reads reach2_runs/*.log; stdlib only; output is
independent of WORKERS: logs are processed in parallel, printed in sorted order)
"""
import ast
import hashlib
import json
import os
import multiprocessing
import random
import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
from reach_fastrefine import refine
from refine_sim import k4_minor_free
import census
import realize

CLIP_MAX = 14   # measured: n=11-12 atoms clip in 0.7-3.7 CPU-s, an n=14 atom in 33 s
LP_TRIES = 10    # cut from 100 (12-18) to bound the screen time on large open atoms

if not __debug__: raise RuntimeError("run with assertions enabled")

JOB = re.compile(r"^job row=(\d+) L1=(\d) table=(\w+): M=(\d+) seed=(\d+) target=(\[.*\])$")
FIN = re.compile(r"^  final L=(\d) (\w+): four-sets=(\d+) queries=\d+ \|F\|=(\d+) \|U\|=(\d+) \|E\|=(\d+) .*"
                 r"verdict=undecided .*atoms_open=(\[.*\]) delete=")


MIN = re.compile(r"^(M\d+): g6 (\S+)\s+n=(\d+) m=\d+ .*edges (\[.*\])$")
CERT = re.compile(r"^\s+certificate x=\((.*)\)\s+w=\((.*)\)\s+w\.x=\d+ > alpha_w=\d+$")


def minimal_list():
    """[(name, g6, n, edges, x, w)] for M1..M26 from REALIZE's log (accepted data, certificates re-checked on use)."""
    lines = (HERE / "realize.log").read_text().splitlines()
    out = []
    for i, line in enumerate(lines):
        m = MIN.match(line)
        if m:
            c = CERT.match(lines[i + 1])
            assert c, line
            x = [Fraction(t) for t in c[1].split(",")]
            w = [int(t) for t in c[2].split(",")]
            out.append((m[1], m[2], int(m[3]), ast.literal_eval(m[4]), x, w))
    assert [o[0] for o in out] == [f"M{i}" for i in range(1, 27)]
    return out


def induced_copy(n, edges, A, adj):
    """an injective phi: range(n) -> A with i~j iff phi(i)~phi(j), or None (plain backtracking)."""
    nb = {i: set() for i in range(n)}
    for a, b in edges:
        nb[a].add(b); nb[b].add(a)
    order = sorted(range(n), key=lambda i: -len(nb[i]))
    A = sorted(A)
    phi = {}

    def go(k):
        if k == n:
            return dict(phi)
        i = order[k]
        used = set(phi.values())
        for v in A:
            if v in used or len(adj[v] & set(A)) < len(nb[i]):
                continue
            if all((v in adj[phi[j]]) == (j in nb[i]) for j in phi):
                phi[i] = v
                r = go(k + 1)
                if r:
                    return r
                del phi[i]
        return None
    return go(0)


def minimal_screen(A, adj, minimal):
    """(iii)/(iv): ('NONHP', name, phi, val, alpha), ('HPERFECT', None, ...) for n <= 8, or None."""
    Aset = set(A)
    sub = {v: adj[v] & Aset for v in A}
    for name, g6, n, edges, x, w in minimal:
        if n > len(A):
            continue
        phi = induced_copy(n, edges, A, sub)
        if phi:
            # re-checked on the induced copy G[phi]: x is 0 off the copy, so w.x and alpha_w are the same numbers
            # as on the whole atom, and h-perfection is hereditary (the atom has G[phi] as an induced subgraph)
            xa = {phi[i]: x[i] for i in phi}
            wa = {phi[i]: w[i] for i in phi}
            val, alpha = census.check_point(set(phi.values()), adj, xa, wa)
            return ("NONHP", name, g6, phi, val, alpha)
    if len(A) <= 8:
        return ("HPERFECT",)
    return None


def clip_screen(A, adj):
    """(v): ('HPERFECT',) or ('NONHP', support, x, w, val, alpha) by exact clipping; None if the atom is too big."""
    if len(A) > CLIP_MAX:
        return None
    A = sorted(A)
    idx = {v: k for k, v in enumerate(A)}
    bits = [sum(1 << idx[u] for u in adj[v] if u in idx) for v in A]
    frac = [p for p in realize.clip(len(A), realize.relaxation_rows(bits)) if p[-1] != 1]
    if not frac:
        return ("HPERFECT",)
    p = min(frac, key=lambda q: (sum(1 for t in q[:-1] if t), q))
    S = [k for k in range(len(A)) if p[k]]
    sidx = {k: j for j, k in enumerate(S)}
    sbits = [sum(1 << sidx[j] for j in S if bits[k] >> j & 1) for k in S]
    x, w, val, alpha = realize.certificate(sbits, realize.relaxation_rows(sbits), tuple(p[k] for k in S) + (p[-1],))
    return ("NONHP", [A[k] for k in S], [x[j] for j in range(len(S))], w, val, alpha)


def apex_bipartite(A, adj):
    """(vii): the least v in A with G[A - v] bipartite, or None (BFS 2-colouring)."""
    for v in sorted(A):
        rest = set(A) - {v}
        col = {}
        ok = True
        for s in sorted(rest):
            if s in col:
                continue
            col[s] = 0
            stack = [s]
            while stack and ok:
                u = stack.pop()
                for z in adj[u] & rest:
                    if z not in col:
                        col[z] = 1 - col[u]
                        stack.append(z)
                    elif col[z] == col[u]:
                        ok = False
                        break
            if not ok:
                break
        if ok:
            return v
    return None


def lp_max(rows, b, w):
    """max w.x over x >= 0, sum_{j in r} x_j <= b_r for r in rows (b >= 0): exact primal simplex on a condensed
    tableau, starting at x = 0, Bland's rule (least label enters, least basic label leaves on ties). Returns (opt, x)."""
    m, n = len(rows), len(w)
    T = []
    for r, rhs in zip(rows, b):
        row = [Fraction(0)] * n + [Fraction(rhs)]
        for j in r:
            row[j] = Fraction(1)
        T.append(row)
    c = [Fraction(v) for v in w]
    z0 = Fraction(0)
    nonb = list(range(n))              # label of the nonbasic variable in column j (x_j: j < n, slack_i: n + i)
    basic = list(range(n, n + m))      # label of the basic variable in row i
    while True:
        cand = [j for j in range(n) if c[j] > 0]
        if not cand:
            break
        s = min(cand, key=lambda j: nonb[j])
        best = None
        for i in range(m):
            if T[i][s] > 0:
                ratio = T[i][n] / T[i][s]
                if best is None or ratio < best[0] or (ratio == best[0] and basic[i] < basic[best[1]]):
                    best = (ratio, i)
        assert best is not None, "unbounded"
        r = best[1]
        p = T[r][s]
        nr = [v / p for v in T[r]]
        nr[s] = 1 / p
        for i in range(m):
            a = T[i][s]
            if i != r and a:
                Ti = T[i]
                for j in range(n + 1):
                    if j != s and nr[j]:
                        Ti[j] -= a * nr[j]
                Ti[s] = -a / p
        cs = c[s]
        for j in range(n):
            if j != s and nr[j]:
                c[j] -= cs * nr[j]
        c[s] = -cs / p
        z0 += cs * nr[n]
        T[r] = nr
        nonb[s], basic[r] = basic[r], nonb[s]
    x = [Fraction(0)] * n
    for i in range(m):
        if basic[i] < n:
            x[basic[i]] = T[i][n]
    assert sum(wj * xj for wj, xj in zip(w, x)) == z0
    return z0, x


def lp_screen(A, adj, H, seed):
    """(viii): ('NONHP', t, w, x, val, alpha) for the first of LP_TRIES weights whose LP optimum beats alpha_w, else None."""
    A = sorted(A)
    S = census.sub(A, adj)
    idx = {v: k for k, v in enumerate(A)}
    rows = [[idx[v] for v in sorted(K)] for K in census.max_cliques(A, S) if len(K) >= 2]
    rows += [[idx[v] for v in sorted(h)] for h in H]
    b = [1] * (len(rows) - len(H)) + [Fraction(len(h) - 1, 2) for h in H]
    rng = random.Random(seed)
    for t in range(LP_TRIES):
        w = [1] * len(A) if t == 0 else [rng.choice((0, 1, 1, 2, 3)) for _ in A]
        opt, x = lp_max(rows, b, w)
        wd = dict(zip(A, w))
        if opt > census.alpha_w(A, S, wd):
            val, alpha = census.check_point(set(A), adj, dict(zip(A, x)), wd)
            return ("NONHP", t, w, x, val, alpha)
    return None


def screen(edges):
    lengths = sorted({b - a for a, b in edges})
    if len(lengths) <= 2:
        return f"TWO_LENGTHS lengths={lengths}"
    for s in sorted({a + b for a, b in edges}):
        rest = {b - a for a, b in edges if a + b != s}
        if len(rest) <= 1:
            d = min(rest) if rest else 1
            return f"SINGLE_PAIR s={s} d={d}"
    return None


def one_log(f):
    """(printed text, tally) for one job log."""
    out = []
    tally = Counter()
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
        U, adj, F, E, origin, steps, nq = refine(C2, tgt, L, table=t2)
        assert (nq, len(F), len(U), len(E)) == tuple(int(g[i]) for i in (3, 4, 5, 6)), (f.name, L, t2)
        U = set(U)
        bad = []
        for c in census.components(U, adj):
            if len(c) < 2:
                continue
            for A in census.atoms(c, adj):
                st, H, an = census.atom_status(A, adj)
                if not st:
                    bad.append((sorted(A), H, an))
        summary = [(len(A), dict(sorted(Counter(len(h) for h in H).items())), len(an)) for A, H, an in bad]
        assert repr(summary) == g[7], (f.name, L, t2, summary, g[7])
        head = f"M={M} row={row} seed={seed} target={tgt} L1={L1} table1={table} L={L} table2={t2}"
        out.append(f"undecided final graph: {head}: {len(bad)} open atom(s)")
        for k, (A, H, an) in enumerate(bad):
            Aset = set(A)
            edges = sorted((a, b) for a in A for b in adj[a] & Aset if a < b)
            odd = sorted({len(h) for h in H})
            verdict = screen(edges)
            tally["atoms"] += 1
            pre = (f"  atom n={len(A)} e={len(edges)} odd holes={dict(sorted(Counter(len(h) for h in H).items()))} "
                   f"longest odd hole={max(odd)} odd antiholes={len(an)} -> ")
            if verdict:
                tally[verdict.split()[0]] += 1
                out.append(pre + f"h-perfect by {verdict} [paper proof, accepted]")
                continue
            if k4_minor_free(A, adj):
                tally["K4FREE"] += 1
                out.append(pre + "h-perfect: no K4 minor, t-perfect by Boulala-Uhry 1979 "
                           "[literature + exact check of the hypothesis]")
            elif (v := apex_bipartite(A, adj)) is not None:
                tally["APEX"] += 1
                out.append(pre + f"h-perfect: G - {v} bipartite, t-perfect by Fonlupt-Uhry 1982 "
                           "[literature + exact check of the hypothesis]")
            elif (ms := minimal_screen(A, adj, minimal)) and ms[0] == "NONHP":
                tally["NONHP"] += 1
                _, name, g6, phi, val, alpha = ms
                out.append(pre + f"NOT h-perfect: induced {name} ({g6}) at {[phi[i] for i in range(len(phi))]}, "
                           f"check_point w.x={val} > alpha_w={alpha} [exact computation]")
            elif ms:
                tally["HPERFECT"] += 1
                out.append(pre + "h-perfect: n <= 8 and no induced M1..M26 (REALIZE.md) [exact computation]")
            elif (cs := clip_screen(A, adj)) and cs[0] == "HPERFECT":
                tally["CLIP_HPERFECT"] += 1
                out.append(pre + "h-perfect: exact clipping, every vertex integral [exact computation]")
            elif cs:
                tally["CLIP_NONHP"] += 1
                _, S, xs, w, val, alpha = cs
                out.append(pre + f"NOT h-perfect: exact clipping, full-support vertex on {len(S)} sites {S}, "
                           f"x=({','.join(map(str, xs))}) w={w} w.x={val} > alpha_w={alpha} [exact computation]")
            elif ls := lp_screen(A, adj, H, f"{head} atom {k}"):
                tally["LP_NONHP"] += 1
                _, t, w, xs, val, alpha = ls
                out.append(pre + f"NOT h-perfect: LP weight #{t} w={w} gives vertex x=({','.join(map(str, xs))}), "
                           f"check_point w.x={val} > alpha_w={alpha} [exact computation]")
            else:
                tally["open"] += 1
                out.append(pre + f"[open] (no K4-minor-free / apex screen, no LP certificate in {LP_TRIES} weights)")
            out.append(f"    sites={A}")
            out.append(f"    edges={edges}")
    return "\n".join(out), tally


def source_key():
    h = hashlib.sha256()
    for name in ("reach2_atoms.py", "reach_fastrefine.py", "refine_sim.py", "realize.py", "realize.log"):
        h.update((HERE / name).read_bytes())
    h.update((HERE.parents[1] / "terminal-census" / "census.py").read_bytes())
    return h.hexdigest()


def cached_log(arg):
    """one_log(f), reusing DIR/<log>.json when its key matches this log and these sources."""
    f, cache, skey = arg
    if cache is None:
        return one_log(f)
    key = hashlib.sha256(f.read_bytes()).hexdigest() + ":" + skey
    path = cache / (f.name + ".json")
    if path.exists():
        d = json.loads(path.read_text())
        if d.get("key") == key:
            return d["text"], Counter(d["tally"])
    text, tally = one_log(f)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps({"key": key, "text": text, "tally": dict(tally)}))
    os.replace(tmp, path)
    return text, tally


def main():
    order = {"ordinary": 0, "final": 1}
    args = sys.argv[1:]
    cache = None
    if args and args[0] == "--cache":   # resumable runs across sessions; output is identical with or without it
        cache = Path(args[1])
        cache.mkdir(exist_ok=True)
        args = args[2:]
    workers = int(args.pop(0)) if args and args[0].isdigit() else 1
    files = [Path(a) for a in args] or HERE.glob("reach2_runs/*_*_*.log")   # args: test on a few logs
    logs = sorted(files,
                  key=lambda f: (int(f.name.split("_")[0]), int(f.name.split("_")[1]), order[f.stem.split("_")[2]]))
    tally = Counter()
    with multiprocessing.Pool(workers) as pool:
        skey = source_key() if cache else None
        for text, t in pool.imap(cached_log, [(f, cache, skey) for f in logs]):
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
