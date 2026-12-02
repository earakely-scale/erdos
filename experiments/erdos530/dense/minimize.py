"""Local search for D ⊆ Z_m with |D| = k minimising the largest Z_m-Sidon
subset (exact, via maxsidon). Usage: python3 minimize.py SOLVER m k iters seed
Prints the best (smallest) value found and its D. Only an upper bound on
g_m(k/m)*sqrt(m) (a heuristic search over D; each evaluation is exact)."""
import random, subprocess, sys
solver, m, k, iters, seed = sys.argv[1], *map(int, sys.argv[2:])
r = random.Random(seed)
def val(D):
    out = subprocess.run([solver], input=f"{m} {len(D)} " + " ".join(map(str, sorted(D))) + "\n",
                         capture_output=True, text=True).stdout.split()
    return int(out[2])
starts = [set(range(k)), set(x for x in range(m) if x % 9 in (0, 1, 3, 7)) if m % 9 == 0 and 4*m//9 == k else None,
          set(r.sample(range(m), k))]
best = None
for D in starts:
    if D is None or len(D) != k: continue
    v = val(D)
    cur, cv = set(D), v
    for it in range(iters):
        a = r.choice(sorted(cur)); b = r.choice([x for x in range(m) if x not in cur])
        nd = (cur - {a}) | {b}
        nv = val(nd)
        if nv <= cv:
            cur, cv = nd, nv
    if best is None or cv < best[0]:
        best = (cv, sorted(cur))
print(m, k, best[0], *best[1])
