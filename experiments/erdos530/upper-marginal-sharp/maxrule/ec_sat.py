#!/usr/bin/env python3
"""Does graph G admit an edge-consistent rule that always picks a MAXIMUM independent set?
Edge-consistent: for no edge uv do sets X (u in X, v notin X) and X' (v in X', u notin X') exist with
  u in f(X), v in f(X+v), v in f(X'), u in f(X'+u).
SAT encoding (cadical): y[X,I] one-hot over maximum independent sets I of G[X]; o_uv per edge picks
which displacement direction is allowed.  Usage: ec_sat.py n  (all graphs on n vertices up to iso)
or ec_sat.py rand n count seed p."""
import sys, itertools, subprocess, os, random, tempfile

def mis_list(n, adj, X):
    verts = [v for v in range(n) if X >> v & 1]
    best, out = -1, []
    # enumerate independent subsets of X
    def rec(i, cur, used):
        nonlocal best, out
        if i == len(verts):
            k = bin(cur).count('1')
            if k > best: best, out = k, [cur]
            elif k == best: out.append(cur)
            return
        v = verts[i]
        rec(i + 1, cur, used)
        if not (adj[v] & cur):
            rec(i + 1, cur | 1 << v, used)
    rec(0, 0, 0)
    return out

def solve(n, edges, want_model=False):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v; adj[v] |= 1 << u
    nv = 0
    y = {}
    clauses = []
    M = {}
    for X in range(1 << n):
        M[X] = mis_list(n, adj, X)
        ids = []
        for I in M[X]:
            nv += 1; y[(X, I)] = nv; ids.append(nv)
        clauses.append(ids)
        for a, b in itertools.combinations(ids, 2):
            clauses.append([-a, -b])
    o = {}
    for (u, v) in edges:
        nv += 1; o[(u, v)] = nv
    for (u, v) in edges:
        for (a, b, sign) in ((u, v, 1), (v, u, -1)):
            # a in X, b notin X, a in f(X), b in f(X+b): allowed only if sign*o true
            for X in range(1 << n):
                if not (X >> a & 1) or (X >> b & 1): continue
                Xb = X | 1 << b
                Ia = [y[(X, I)] for I in M[X] if I >> a & 1]
                Jb = [y[(Xb, J)] for J in M[Xb] if J >> b & 1]
                for s in Ia:
                    for t in Jb:
                        clauses.append([sign * o[(u, v)], -s, -t])
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', delete=False, dir=os.environ.get('TMPDIR', '/tmp')) as fh:
        fh.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses: fh.write(' '.join(map(str, c)) + ' 0\n')
        fn = fh.name
    r = subprocess.run(['cadical', '-q', fn], capture_output=True, text=True)
    os.unlink(fn)
    sat = 's SATISFIABLE' in r.stdout
    if not sat:
        assert 's UNSATISFIABLE' in r.stdout, r.stdout[:200]
    if want_model and sat:
        vals = set()
        for line in r.stdout.splitlines():
            if line.startswith('v'):
                vals.update(int(t) for t in line.split()[1:] if int(t) > 0)
        f = {X: I for (X, I), k in y.items() if k in vals}
        ori = {e: (k in vals) for e, k in o.items()}
        return sat, f, ori
    return sat

def canon(n, edges):
    best = None
    for p in itertools.permutations(range(n)):
        key = tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in edges))
        if best is None or key < best: best = key
    return best

def connected(n, edges):
    adj = {i: set() for i in range(n)}
    for u, v in edges: adj[u].add(v); adj[v].add(u)
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y_ in adj[x]:
            if y_ not in seen: seen.add(y_); st.append(y_)
    return len(seen) == n

if __name__ == '__main__':
    if sys.argv[1] == 'rand':
        n, cnt, seed, p = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
        rng = random.Random(seed); bad = 0; tot = 0
        for _ in range(cnt):
            E = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
            if not connected(n, E): continue
            tot += 1
            if not solve(n, E):
                bad += 1; print('UNSAT', n, E, flush=True)
        print(f'n={n} connected tested={tot} unsat={bad}')
    else:
        n = int(sys.argv[1])
        pairs = list(itertools.combinations(range(n), 2))
        seen = set(); tot = 0; bad = 0
        for mask in range(1 << len(pairs)):
            E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if not connected(n, E): continue
            c = canon(n, E)
            if c in seen: continue
            seen.add(c); tot += 1
            if not solve(n, list(c)):
                bad += 1; print('UNSAT', n, list(c), flush=True)
        print(f'n={n} connected graphs={tot} unsat={bad}')
