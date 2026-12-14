# Erdős #436 four_two: the stages of ErdosSwarm/Erdos436FourTwo.lean and the sharpness witness w.
# Usage (from the repository root): python3 experiments/erdos436/four_two/gen.py > stages.lean
# stderr: the DFS closes at B = 1224 (668 nodes) and fails at B = 1223; w hits only n = 1224.
# stdout: the `def stages` block, as pasted into the module. Needs sympy.
import sys
from sympy import factorint, primerange
B = 1224  # n <= B, n+1 <= B+1
P = list(primerange(2, 42))
idx = {p: i for i, p in enumerate(P)}
def fl(n):
    f = factorint(n)
    if any(q > 41 for q in f): return None
    return sorted(i for q, e in f.items() for i in [idx[q]] * e)
st = [[] for _ in P]
for n in range(1, B + 1):
    a, b = fl(n), fl(n + 1)
    if a is None or b is None: continue
    m = max(a + b)
    st[m].append((a, b, n))
# dfs check + node count
k = 4
def ev(a, l): return sum(a[i] for i in l) % k
nodes = 0
def dfs(i, a, bound):
    global nodes
    if i >= len(P): return False
    for c in range(k):
        nodes += 1
        a.append(c)
        hit = any(n <= bound and ev(a, x) == 0 and ev(a, y) == 0 for x, y, n in st[i])
        ok = hit or dfs(i + 1, a, bound)
        a.pop()
        if not ok: return False
    return True
print("B=1224:", dfs(0, [], 1224), nodes, file=sys.stderr)
nodes = 0
print("B=1223:", dfs(0, [], 1223), nodes, file=sys.stderr)
# surviving assignment for 1223
def find(i, a):
    if i >= len(P): return list(a)
    for c in range(k):
        a.append(c)
        hit = any(n <= 1223 and ev(a, x) == 0 and ev(a, y) == 0 for x, y, n in st[i])
        if not hit:
            r = find(i + 1, a)
            if r: return r
        a.pop()
    return None
w = find(0, [])
print("w =", w, file=sys.stderr)
hits = [(n) for s in st for x, y, n in s if ev(w, x) == 0 and ev(w, y) == 0]
print("hits under w:", hits, file=sys.stderr)
print("total pairs:", sum(len(s) for s in st), [len(s) for s in st], file=sys.stderr)
def L(l): return "[" + ", ".join(map(str, l)) + "]"
out = []
for i, s in enumerate(st):
    out.append(f"  -- stage {i} (p = {P[i]})")
    items = ", ".join(f"({L(x)}, {L(y)})" for x, y, n in s)
    out.append(f"  [{items}]" + ("]" if i == len(st) - 1 else ","))
print("def stages : List (List (List ℕ × List ℕ)) := [")
print("\n".join(out))
