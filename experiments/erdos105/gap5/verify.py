# Independent check of FOUND sets from search.c: rebuild the lines of A in exact integer arithmetic, find an
# explicit B with |B| <= NB made of intersection points of lines of A outside A (also at infinity),
# and check: A not collinear, B ∩ A = ∅, every line through two points of A meets B.
# Usage: python3 verify.py NB LOG...
import sys, re, itertools
from math import gcd
def norm(v):
    g = 0
    for c in v: g = gcd(g, abs(c))
    v = tuple(c // g for c in v)
    for c in v:
        if c: return tuple(-x for x in v) if c < 0 else v
def cross(a, b): return norm((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]))
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def find_B(A, NB):
    Ls = sorted({cross(p, q) for p, q in itertools.combinations(A, 2)})
    Aset = set(A); pts = {}
    for l, m in itertools.combinations(Ls, 2):
        X = cross(l, m)
        if X not in Aset: pts[X] = frozenset(i for i, u in enumerate(Ls) if dot(u, X) == 0)
    cl = sorted(pts.items(), key=lambda kv: -len(kv[1]))
    def go(unc, b):
        if not unc: return []
        if b == 0: return None
        L0 = min(unc)
        for X, mk in cl:
            if L0 in mk:
                r = go(unc - mk, b - 1)
                if r is not None: return [X] + r
        return None  # B is built from intersection points only, so FAIL could also mean a one-line B point was needed
    return Ls, go(frozenset(range(len(Ls))), NB)
NB = int(sys.argv[1]); n = bad = 0
for path in sys.argv[2:]:
    for ln in open(path):
        if not ln.startswith('FOUND:'): continue
        n += 1
        A = [norm(tuple(map(int, t.split(',')))) for t in re.findall(r'\(([-\d,]+)\)', ln)]
        Ls, B = find_B(A, NB)
        ok = (B is not None and len(Ls) > 1 and len(set(A)) == len(A) and not set(B) & set(A) and len(B) <= NB
              and all(any(dot(l, b) == 0 for b in B) for l in Ls)
              and all(any(dot(cross(p, q), b) == 0 for b in B) for p, q in itertools.combinations(A, 2)))
        if not ok: bad += 1
        if n <= 3 or not ok: print("A", A, "\n  B", B, "OK" if ok else "FAIL")
print("checked", n, "failed", bad)
