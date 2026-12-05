"""Exact search for the three-type system (04)|2|6 and the merged system (04)|(26).
usage: sat3.py MODEL N TARGET [timeout]   MODEL in p3c p3i p2c p2i (c = columns mod N, i = interval [0,N))
Prints SAT with the sets, or UNSAT, or UNKNOWN."""
import sys, subprocess, os, tempfile, itertools
model, N = sys.argv[1], int(sys.argv[2])
TS = [int(t) for t in sys.argv[3].split(',')]
T = TS[0]
tlim = int(sys.argv[4]) if len(sys.argv) > 4 else 600
cyc = model.endswith('c')
tiling = model.startswith('p3t')
label = model
if tiling: model = 'p3' + model[3:]
types = ['A', 'X', 'Y'] if model.startswith('p3') else ['A', 'B']
var = {(t, c): 1 + i * N + c for i, t in enumerate(types) for c in range(N)}
nv = len(types) * N
clauses = set()
def forbid(*lits):
    clauses.add(tuple(sorted(set(-var[l] for l in lits))))
def norm(v):
    if cyc: return v % N
    return v if 0 <= v < N else None
R = range(N)
# (i) difference sets: t - t' = u - u', t != t', not the same ordered pair
for T1, T2 in itertools.combinations_with_replacement(types, 2):
    for c in R:
        for d in (range(1, N) if cyc else range(-(N - 1), N)):
            if d == 0: continue
            c2 = norm(c + d)
            if c2 is None: continue
            for e in R:
                e2 = norm(e + d)
                if e2 is None: continue
                if T1 == T2 and e == c: continue
                forbid((T1, c), (T1, c2), (T2, e), (T2, e2))
if model.startswith('p3'):
    for a in R:
        for a2 in R:
            for x in R:
                # (ii) x - y = a - a2, a != a2
                if a != a2:
                    y = norm(x - (a - a2))
                    if y is not None: forbid(('X', x), ('Y', y), ('A', a), ('A', a2))
                # (iii) x + x2 = a + a2, a != a2
                if a != a2:
                    x2 = norm(a + a2 - x)
                    if x2 is not None: forbid(('X', x), ('X', x2), ('A', a), ('A', a2))
                if tiling and a == a2:
                    x2 = norm(2 * a - x)
                    if x2 is not None: forbid(('X', x), ('X', x2), ('A', a))
                    if a == 0: forbid(('X', x), ('Y', x))
                # (iv) x + y = a + a2
                y = norm(a + a2 - x)
                if y is not None: forbid(('X', x), ('Y', y), ('A', a), ('A', a2))
else:
    for a in R:
        for a2 in R:
            for b in R:
                b2 = norm(a + a2 - b)
                if b2 is None: continue
                if a == a2 and b == b2: continue
                forbid(('A', a), ('A', a2), ('B', b), ('B', b2))
cl = [list(c) for c in clauses]
if cyc: cl.append([var[('A', 0)]])
nxt = nv + 1
def at_least(vs, T):
    """sequential counter: at least T of the variables vs"""
    global nxt
    if T <= 0: return
    prev = [None] * (T + 1)
    for i, v in enumerate(vs, 1):
        cur = [None] * (T + 1)
        for j in range(1, min(i, T) + 1):
            cur[j] = nxt; nxt += 1
            # cur[j] -> prev[j] or (v and prev[j-1])
            cl.append([-cur[j], v] + ([prev[j]] if prev[j] is not None else []))
            if j >= 2:
                cl.append([-cur[j]] + ([prev[j - 1]] if prev[j - 1] is not None else [])
                          + ([prev[j]] if prev[j] is not None else []))
        prev = cur
    cl.append([prev[T]])
if len(TS) == 1:
    at_least(list(range(1, nv + 1)), T)
else:
    for i, t in enumerate(TS):
        at_least([var[(types[i], c)] for c in R], t)
fd, fn = tempfile.mkstemp(suffix='.cnf')       # the system's temporary directory; nothing is written to the repository
try:
    with os.fdopen(fd, 'w') as f:
        f.write(f'p cnf {nxt - 1} {len(cl)}\n')
        f.write('\n'.join(' '.join(map(str, c)) + ' 0' for c in cl) + '\n')
    r = subprocess.run(['cadical', '-q', '-t', str(tlim), fn], capture_output=True, text=True)
finally:
    os.remove(fn)
if r.returncode == 10:
    lits = [int(t) for line in r.stdout.splitlines() if line.startswith('v') for t in line.split()[1:]]
    pos = set(l for l in lits if l > 0)
    sets = {t: [c for c in R if var[(t, c)] in pos] for t in types}
    print(label, N, sys.argv[3], 'SAT', sets, flush=True)
elif r.returncode == 20:
    print(label, N, sys.argv[3], 'UNSAT', flush=True)
else:
    print(label, N, sys.argv[3], 'UNKNOWN', flush=True)
