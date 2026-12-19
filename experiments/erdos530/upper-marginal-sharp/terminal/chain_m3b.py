"""CHAIN_LEMMA_M3B.md exact check (stdlib): family C2 on 6-vertex cores, chains m = 2 and 3.
For every connected core H on 6 vertices (112 classes, chain_m3.cores), every edge orbit e (chain_m3.canon with a
mark) and every set S of exactly TWO other edges of H, each subdivided once: G'_k = H with e replaced by a path with
k = 0, 1 interior vertices and G_k = the same with k + 2, so the chain of G has m = k + 2 = 2, 3 (m = 3 is
s, y, t versus s, x1, x2, x3, t).
h-perfection of both is decided by chain_lemma/chain_check.hp (complete DD vertex enumeration of HSTAB with the
stable-set / fractional-point cross-checks).  This is the family t-5bc711624e could not fit; it runs
in a 4-process pool, and the output order is fixed.
The function definitions of chain_check.py and chain_m3.py are loaded from their sources with ast (imports + defs
only, since neither file has a __main__ guard); nothing is copied.
Usage: python3 -IB chain_m3b.py > chain_m3b.log"""
import sys, ast, itertools, time, resource
from pathlib import Path
from multiprocessing import Pool
HERE = Path(__file__).resolve().parent
D = HERE / "chain_lemma"
sys.path.insert(0, str(D))

def _defs(path, ns):
    t = ast.parse(path.read_text())
    t.body = [x for x in t.body if isinstance(x, (ast.Import, ast.ImportFrom, ast.FunctionDef))]
    exec(compile(t, str(path), "exec"), ns)
    return ns

cc = _defs(D / "chain_check.py", {"__file__": str(D / "chain_check.py"), "__name__": "chain_check"})
m3 = _defs(HERE / "chain_m3.py", {"__file__": str(HERE / "chain_m3.py"), "__name__": "chain_m3"})
hp, subdivide = cc["hp"], cc["subdivide"]
canon, cores = m3["canon"], m3["cores"]
N, KMAX = 6, 1   # core size; G' chain has k = 0..KMAX interior vertices, G has k + 2 (m = 2, 3)

def job(arg):
    E, e, S = arg
    return [hp(*subdivide(N, E, e, k, set(S))) for k in range(KMAX + 3)]

if __name__ == "__main__":
    t0 = time.time()
    C = cores(N)
    print(f"n={N}: {len(C)} connected core graphs up to isomorphism", flush=True)
    jobs = []
    for E in C:
        orbits = {}
        for e in E: orbits.setdefault(canon(N, E, e), e)
        for e in orbits.values():
            rest = [f for f in E if f != e]
            for S in itertools.combinations(rest, 2): jobs.append((E, e, S))
    print(f"family C2 (exactly two other edges subdivided once), {len(jobs)} (H, e, S) triples, one pair per m", flush=True)
    with Pool(4) as pool:
        res = pool.map(job, jobs, chunksize=8)
    fwd = {}
    for m in range(2, KMAX + 3):
        cnt = {}
        for (E, e, S), h in zip(jobs, res):
            a, b = h[m - 2], h[m]
            key = f"{'H' if a else 'N'}{'H' if b else 'N'}"; cnt[key] = cnt.get(key, 0) + 1
            if a and not b and m >= 3: print(f"FORWARD FAILS AT m = {m}:", E, e, S, flush=True)
            if b and not a: print(f"CONVERSE COUNTEREXAMPLE at m = {m}:", E, e, S, flush=True)
        fwd[m] = cnt.get("HN", 0)
        print(f"n={N} family C2 m={m}: pairs {len(jobs)}  (G',G) HH {cnt.get('HH', 0)} HN {cnt.get('HN', 0)} "
              f"NH {cnt.get('NH', 0)} NN {cnt.get('NN', 0)}", flush=True)
    print("forward failures (G' h-perfect, G not) by m:", fwd)
    ru = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
    rc = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    print(f"wall {time.time() - t0:.1f}s peak RSS parent {ru} MB, largest child {rc} MB", file=sys.stderr)
