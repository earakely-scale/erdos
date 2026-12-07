#!/usr/bin/env python3
"""Decide 'every 3-colouring of K_m has a monochromatic C_n' by lazy clause generation.

Variables: x(e, c) = edge e has colour c (c = 0, 1, 2).  Clauses:
  * every edge gets a colour (x(e,0) v x(e,1) v x(e,2));  no at-most-one clauses are
    needed: every constraint below is monotone, so any model gives a colouring by
    keeping one true colour per edge;
  * symmetry breaking / cube: vertex 0 has the largest monochromatic degree D = d0 of
    the colouring; colours are renamed so that its colour degrees are d0 >= d1 >= d2,
    and vertices 1..m-1 so that edge {0, j} has colour 0 for j <= d0, colour 1 for the
    next d1 vertices, colour 2 for the rest.  One SAT instance per profile (d0, d1, d2).
    With --maxdeg every vertex gets 'colour-c degree <= d0' (sequential counters);
  * cycle clauses, added lazily: whenever the solver returns a colouring, every
    monochromatic C_n found in it (up to --cap per colour) is forbidden in all three
    colours, and the solver is restarted.  UNSAT = no colouring in this cube.

Last line: the verdict for K_m over all cubes (NO-MONO-FREE-COLOURING, COLOURING-FOUND or
UNDECIDED); with --only d0,d1,d2 it is CUBE-UNSAT, CUBE-SAT, CUBE-TIMEOUT or CUBE-DUMPED
for that cube alone (a CUBE-SAT colouring is a colouring of K_m; CUBE-UNSAT is not a
statement about K_m).  --only takes only cube profiles, d0 >= d1 >= d2 >= 0 with
d0 + d1 + d2 = m - 1; any other value, empty included, is an argparse error (exit code 2).

The loop calls the cadical binary afresh each round (no incremental API here), so run
times are an upper bound on what an incremental solver would need.
"""
import argparse, itertools, json, os, random, subprocess, sys, tempfile, time


def edge_index(m):
    idx = {}
    for i, (u, v) in enumerate(itertools.combinations(range(m), 2)):
        idx[(u, v)] = i
        idx[(v, u)] = i
    return idx


def find_cycles(adj, m, n, cap, rng):
    """Up to `cap` n-cycles of the graph (adjacency bitmasks), canonical vertex lists."""
    out = []
    starts = list(range(m))
    rng.shuffle(starts)
    for s in starts:
        higher = 0
        for u in range(s + 1, m):
            higher |= 1 << u
        if bin(adj[s] & higher).count("1") < 2:
            continue
        path = [s]
        used = 1 << s
        # iterative DFS with explicit stacks of candidate bitmasks
        stack = [adj[s] & higher]
        while stack:
            cand = stack[-1]
            if cand == 0:
                stack.pop()
                v = path.pop()
                used &= ~(1 << v)
                continue
            low = cand & -cand
            stack[-1] = cand & ~low
            v = low.bit_length() - 1
            if len(path) == n - 1:
                # v is the last vertex; close back to s, avoid mirror duplicates
                if (adj[v] >> s) & 1 and path[1] < v:
                    out.append(path + [v])
                    if len(out) >= cap:
                        return out
                continue
            path.append(v)
            used |= 1 << v
            stack.append(adj[v] & higher & ~used)
    return out


def has_cycle(adj, m, n):
    return bool(find_cycles(adj, m, n, 1, random.Random(0)))


class Formula:
    def __init__(self, m):
        self.m = m
        self.idx = edge_index(m)
        self.E = m * (m - 1) // 2
        self.nvars = 3 * self.E
        self.clauses = []

    def x(self, u, v, c):
        return 3 * self.idx[(u, v)] + c + 1

    def new(self):
        self.nvars += 1
        return self.nvars

    def at_most(self, lits, k):
        """Sinz sequential counter: at most k of lits true."""
        nl = len(lits)
        if k >= nl:
            return
        if k == 0:
            for l in lits:
                self.clauses.append([-l])
            return
        s = [[self.new() for _ in range(k)] for _ in range(nl - 1)]
        self.clauses.append([-lits[0], s[0][0]])
        for j in range(1, k):
            self.clauses.append([-s[0][j]])
        for i in range(1, nl - 1):
            self.clauses.append([-lits[i], s[i][0]])
            self.clauses.append([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.clauses.append([-s[i - 1][j], s[i][j]])
            self.clauses.append([-lits[i], -s[i - 1][k - 1]])
        self.clauses.append([-lits[nl - 1], -s[nl - 2][k - 1]])

    def lex_le(self, cols, i, j):
        """(colour(i,k))_k <=lex (colour(j,k))_k, colours ordered 0 < 1 < 2."""
        e = None  # e: the prefix so far is equal (None = empty prefix, true)
        for k in cols:
            pre = [] if e is None else [-e]
            for a, b in ((1, 0), (2, 0), (2, 1)):
                self.clauses.append(pre + [-self.x(i, k, a), -self.x(j, k, b)])
            if k == cols[-1]:
                break
            ne = self.new()
            for c in range(3):
                self.clauses.append(pre + [-self.x(i, k, c), -self.x(j, k, c), ne])
            e = ne

    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            f.write("".join(" ".join(map(str, c)) + " 0\n" for c in self.clauses))


def run_cadical(cnf, timeout, proof=None):
    cmd = ["cadical", "-q", f"-t", str(int(timeout)), cnf]
    if proof:
        cmd += ["--lrat=true", "--binary=false", proof]
    t = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t
    status = None
    model = set()
    for line in r.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            for tok in line[2:].split():
                k = int(tok)
                if k > 0:
                    model.add(k)
    return status, model, dt


def solve_cube(n, m, prof, args, rng, log):
    F = Formula(m)
    for (u, v) in itertools.combinations(range(m), 2):
        F.clauses.append([F.x(u, v, 0), F.x(u, v, 1), F.x(u, v, 2)])
    d0, d1, d2 = prof
    j = 1
    for c, d in enumerate(prof):
        for _ in range(d):
            F.clauses.append([F.x(0, j, c)])
            j += 1
    if args.lex:
        # exactly one colour per edge (the lex constraints are not monotone)
        for (u, v) in itertools.combinations(range(m), 2):
            for a, b in ((0, 1), (0, 2), (1, 2)):
                F.clauses.append([-F.x(u, v, a), -F.x(u, v, b)])
        # vertices in the same colour block of vertex 0 are interchangeable; the
        # lex-leader constraint of the transposition (i j) under the row-major edge
        # order implies row i <=lex row j over the columns k not in {i, j}
        blocks, j = [], 1
        for d in prof:
            blocks.append(list(range(j, j + d)))
            j += d
        for blk in blocks:
            for i, jj in itertools.combinations(blk, 2):
                F.lex_le([k for k in range(1, m) if k not in (i, jj)], i, jj)
    if args.maxdeg:
        for v in range(1, m):
            for c in range(3):
                F.at_most([F.x(v, u, c) for u in range(m) if u != v], d0)
    seen = set()
    if args.dump_base:
        F.write(args.dump_base)
        star = "".join(str(c) for c, d in enumerate(prof) for _ in range(d))
        return dict(profile=prof, result="DUMPED", base=args.dump_base, star=star,
                    vars=F.nvars, clauses=len(F.clauses))
    if args.full:
        kadj = [((1 << m) - 1) & ~(1 << v) for v in range(m)]
        for cyc in find_cycles(kadj, m, n, 10 ** 9, random.Random(0)):
            seen.add(tuple(cyc))
            edges = [(cyc[i], cyc[(i + 1) % n]) for i in range(n)]
            for cc in range(3):
                F.clauses.append([-F.x(u, v, cc) for (u, v) in edges])
    base = len(F.clauses)
    rounds = 0
    solve_time = 0.0
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cnf = os.path.join(td, "f.cnf")
        while True:
            rounds += 1
            F.write(cnf)
            left = args.timeout - (time.time() - t0)
            if left <= 1:
                return dict(profile=prof, result="TIMEOUT", rounds=rounds, cycles=len(seen),
                            clauses=len(F.clauses), solve_s=round(solve_time, 2),
                            wall_s=round(time.time() - t0, 2))
            status, model, dt = run_cadical(cnf, left)
            solve_time += dt
            if status == "UNSATISFIABLE":
                res = dict(profile=prof, result="UNSAT", rounds=rounds, cycles=len(seen),
                           clauses=len(F.clauses), base_clauses=base,
                           solve_s=round(solve_time, 2), wall_s=round(time.time() - t0, 2))
                if args.keep:
                    tag = f"n{n}_m{m}_{d0}-{d1}-{d2}"
                    keep = os.path.join(args.keep, tag + ".cnf")
                    F.write(keep)
                    res["cnf"] = keep
                    if args.proof:
                        pf = os.path.join(args.keep, tag + ".lrat")
                        st, _, pdt = run_cadical(keep, 3600, proof=pf)
                        res["proof_s"] = round(pdt, 2)
                        res["proof_bytes"] = os.path.getsize(pf)
                return res
            if status != "SATISFIABLE":
                return dict(profile=prof, result="TIMEOUT", rounds=rounds, cycles=len(seen),
                            clauses=len(F.clauses), solve_s=round(solve_time, 2),
                            wall_s=round(time.time() - t0, 2))
            # decode one colour per edge
            adj = [[0] * m for _ in range(3)]
            col = {}
            for (u, v) in itertools.combinations(range(m), 2):
                cs = [c for c in range(3) if F.x(u, v, c) in model]
                c = cs[0]
                col[(u, v)] = c
                adj[c][u] |= 1 << v
                adj[c][v] |= 1 << u
            new = 0
            for c in range(3):
                for cyc in find_cycles(adj[c], m, n, args.cap, rng):
                    key = tuple(cyc)
                    if key in seen:
                        continue
                    seen.add(key)
                    edges = [(cyc[i], cyc[(i + 1) % n]) for i in range(n)]
                    for cc in range(3):
                        F.clauses.append([-F.x(u, v, cc) for (u, v) in edges])
                    new += 1
            if new == 0:
                # colouring with no monochromatic C_n: verify exhaustively and return it
                assert not any(has_cycle(adj[c], m, n) for c in range(3))
                return dict(profile=prof, result="SAT", rounds=rounds, cycles=len(seen),
                            clauses=len(F.clauses), solve_s=round(solve_time, 2),
                            wall_s=round(time.time() - t0, 2),
                            colouring="".join(str(col[e]) for e in itertools.combinations(range(m), 2)))
            if args.verbose and rounds % args.verbose == 0:
                print(f"  round {rounds}: +{new} cycles, {len(seen)} total, "
                      f"{len(F.clauses)} clauses, solve {solve_time:.1f}s", file=log, flush=True)


def profiles(m, maxdeg):
    out = []
    for d0 in range(m - 1, -1, -1):
        for d1 in range(min(d0, m - 1 - d0), -1, -1):
            d2 = m - 1 - d0 - d1
            if d2 <= d1:
                out.append((d0, d1, d2))
    if maxdeg:
        out = [p for p in out if p[0] >= -(-(m - 1) // 3)]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("m", type=int)
    ap.add_argument("--cap", type=int, default=200, help="cycles added per colour per round")
    ap.add_argument("--timeout", type=float, default=600, help="seconds per cube")
    ap.add_argument("--maxdeg", action="store_true", help="vertex 0 has the maximum colour degree")
    ap.add_argument("--full", action="store_true", help="add every n-cycle up front (small cases)")
    ap.add_argument("--lex", action="store_true", help="lex-leader rows within colour blocks of vertex 0")
    ap.add_argument("--dump-base", help="write the cube's CNF without cycle clauses and stop (with --only)")
    ap.add_argument("--only", help="solve one profile d0,d1,d2 (the last line then gives "
                    "a cube-only verdict CUBE-UNSAT/CUBE-SAT/CUBE-TIMEOUT, not a verdict for K_m)")
    ap.add_argument("--stop-sat", action="store_true", help="stop at the first SAT cube")
    ap.add_argument("--keep", help="folder for final UNSAT CNFs (and proofs with --proof)")
    ap.add_argument("--proof", action="store_true")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--verbose", type=int, default=0)
    args = ap.parse_args()
    if args.dump_base and args.only is None:
        ap.error("--dump-base needs --only")
    rng = random.Random(args.seed)
    profs = profiles(args.m, args.maxdeg)
    if args.only is not None:
        # Only cubes of the cover are accepted: d0 >= d1 >= d2 >= 0 with d0 + d1 + d2 = m - 1
        # (any other triple used to crash later with a KeyError on a missing star edge).
        # An empty value (--only= or --only "$unset") is an error too, not "all cubes".
        try:
            prof = tuple(int(t) for t in args.only.split(","))
        except ValueError:
            prof = ()
        if prof not in profiles(args.m, args.maxdeg):
            ap.error(f"--only {args.only!r}: not a cube profile for m={args.m}; need three integers "
                     f"d0 >= d1 >= d2 >= 0 with d0+d1+d2 = m-1 = {args.m - 1}")
        profs = [prof]
    print(f"n={args.n} m={args.m} cubes={len(profs)} maxdeg={args.maxdeg} cap={args.cap} "
          f"seed={args.seed} full={args.full} lex={args.lex}", flush=True)
    t0 = time.time()
    summary = dict(SAT=0, UNSAT=0, TIMEOUT=0, DUMPED=0)
    for p in profs:
        r = solve_cube(args.n, args.m, p, args, rng, sys.stdout)
        summary[r["result"]] += 1
        print(json.dumps(r), flush=True)
        if r["result"] == "SAT" and args.stop_sat:
            break
    if args.only is not None:
        # One cube says nothing about K_m as a whole unless it is SAT: an UNSAT cube only
        # excludes colourings with that profile at vertex 0.
        verdict = "CUBE-" + r["result"]
        scope = dict(scope=f"cube {args.only} only; other cubes not run" + (
            f"; its colouring is a mono-C_{args.n}-free colouring of K_{args.m}"
            if r["result"] == "SAT" else f", no verdict for K_{args.m}"))
    else:
        verdict = ("NO-MONO-FREE-COLOURING" if summary["SAT"] == 0 and summary["TIMEOUT"] == 0
                   else "COLOURING-FOUND" if summary["SAT"] else "UNDECIDED")
        scope = {}
    print(json.dumps(dict(n=args.n, m=args.m, verdict=verdict, **scope, **summary,
                          total_s=round(time.time() - t0, 2))), flush=True)


if __name__ == "__main__":
    main()
