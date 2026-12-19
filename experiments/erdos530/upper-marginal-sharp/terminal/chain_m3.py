"""CHAIN_LEMMA_M3.md exact check (stdlib).  Extends chain_lemma/chain_check.py to core graphs on 6 and 7 vertices.
chain_check.py has no __main__ guard, so its function definitions (canon, connected, subdivide, hp) are loaded from
its source with ast (imports + defs only; its top-level run is skipped), not copied.
For every connected core H on n vertices, every edge orbit e (orbits under Aut(H) by chain_check.canon with a mark),
k = 0..4: G'_k = H with e replaced by a path with k interior vertices, G_k = the same with k+2 (chain m = k+2).
Families: A = no other edge subdivided; C1 = exactly one other edge subdivided once. (Two subdivided edges, as
t-ef5c43f6a2's family C did for n = 5, does not fit the 15-minute budget at n = 6: about 6x the C1 work.)
For n = 7 only family A is run.
Usage: python3 -IB chain_m3.py 7"""
import sys, ast, itertools, time, resource
from pathlib import Path
D = Path(__file__).resolve().parent / "chain_lemma"
sys.path.insert(0, str(D))
_t = ast.parse((D / "chain_check.py").read_text())
_t.body = [x for x in _t.body if isinstance(x, (ast.Import, ast.ImportFrom, ast.FunctionDef))]
cc = {"__file__": str(D / "chain_check.py"), "__name__": "chain_check"}
exec(compile(_t, str(D / "chain_check.py"), "exec"), cc)
hp, subdivide, connected = cc["hp"], cc["subdivide"], cc["connected"]

def inv_order(n, E):
    """isomorphism-invariant vertex classes (refined degree partition), in a canonical order"""
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    col = [len(adj[v]) for v in range(n)]
    for _ in range(n):
        sig = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(n)]
        keys = sorted(set(sig)); new = [keys.index(s) for s in sig]
        if len(set(new)) == len(set(col)): col = new; break
        col = new
    return col

def canon(n, E, mark=None):
    """canonical form: min key over the permutations that respect the invariant classes (same result for isomorphic
    inputs because the classes and their order are isomorphism-invariant)"""
    col = inv_order(n, E)
    classes = [[v for v in range(n) if col[v] == c] for c in sorted(set(col))]
    best = None
    for parts in itertools.product(*[itertools.permutations(c) for c in classes]):
        order = [v for p in parts for v in p]
        p = [0] * n
        for i, v in enumerate(order): p[v] = i
        key = (tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)),
               tuple(sorted((p[mark[0]], p[mark[1]]))) if mark else None)
        if best is None or key < best: best = key
    return best

def cores(n):
    if n == 2: return [[(0, 1)]]
    seen, out = set(), []
    for E0 in cores(n - 1):
        for r in range(1, n):
            for N in itertools.combinations(range(n - 1), r):
                E = E0 + [(v, n - 1) for v in N]
                c = canon(n, E)
                if c not in seen: seen.add(c); out.append(list(c[0]))
    return out   # every connected graph on n vertices has a non-cut vertex, so this reaches every class

nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
KMAX = 4
t0 = time.process_time()
fails = []
for n in range(6, nmax + 1):
    C = cores(n)
    print(f"n={n}: {len(C)} connected core graphs up to isomorphism", flush=True)
    for fam in (("A", "C1") if n == 6 else ("A",)):
        cnt = {}
        for E in C:
            orbits = {}
            for e in E: orbits.setdefault(canon(n, E, e), e)
            for e in orbits.values():
                rest = [f for f in E if f != e]
                r = {"A": 0, "C1": 1}[fam]
                for S in itertools.combinations(rest, r):
                    h = [hp(*subdivide(n, E, e, k, set(S))) for k in range(KMAX + 3)]
                    for k in range(KMAX + 1):
                        key = (k + 2, h[k], h[k + 2])
                        cnt[key] = cnt.get(key, 0) + 1
                        if h[k] != h[k + 2]: fails.append((n, fam, E, e, S, k, h[k], h[k + 2]))
        for m in range(2, KMAX + 3):
            row = {f"{'H' if a else 'N'}{'H' if b else 'N'}": cnt.get((m, a, b), 0) for a in (True, False) for b in (True, False)}
            print(f"n={n} family {fam} m={m}: pairs {sum(row.values())}  (G',G) HH {row['HH']} HN {row['HN']} NH {row['NH']} NN {row['NN']}", flush=True)
fwd = [f for f in fails if f[6] and not f[7]]
conv = [f for f in fails if f[7] and not f[6]]
print("forward failures (G' h-perfect, G not) by m:", {m: sum(1 for f in fwd if f[5] + 2 == m) for m in range(2, KMAX + 3)})
for f in fwd:
    if f[5] + 2 >= 3: print("FORWARD FAILS AT m >= 3:", f)
print("converse failures (G h-perfect, G' not):", len(conv))
for f in conv: print("CONVERSE COUNTEREXAMPLE", f)
print(f"cpu {time.process_time() - t0:.1f}s peak RSS {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024} MB", file=sys.stderr)
