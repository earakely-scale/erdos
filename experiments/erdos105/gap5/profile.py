# Line profiles of gap-4 (10/6) solutions found by search.c.  For each FOUND set A, report: the number of lines
# of A; the sizes of its lines with >= 3 points; whether all 4-point lines pass through one common point of A;
# and the multiset of "number of >= 3-point lines through each point of A".
# Usage: python3 profile.py LOG...
import sys, re, itertools
from collections import Counter
from math import gcd
def norm(v):
    g = 0
    for c in v: g = gcd(g, abs(c))
    v = tuple(c // g for c in v)
    for c in v:
        if c: return tuple(-x for x in v) if c < 0 else v
def cross(a, b): return norm((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]))
def lines_of(A):
    L = {}
    for p, q in itertools.combinations(A, 2): L.setdefault(cross(p, q), set()).update([p, q])
    return list(L.values())
stats = Counter(); total = 0
for path in sys.argv[1:]:
    for ln in open(path):
        if not ln.startswith('FOUND:'): continue
        total += 1
        A = [norm(tuple(map(int, t.split(',')))) for t in re.findall(r'\(([-\d,]+)\)', ln)]
        L = lines_of(A)
        prof = tuple(sorted((len(l) for l in L if len(l) >= 3), reverse=True))
        four = [l for l in L if len(l) == 4]
        common = set.intersection(*four) if four else set()
        conc = "4-lines concurrent at a point of A" if len(common) == 1 else "4-lines NOT concurrent in A"
        inc = Counter(p for l in L if len(l) >= 3 for p in l)
        desc = "%s; >=3-lines per point %s" % (conc, tuple(sorted((inc[p] for p in A), reverse=True)))
        stats[(len(L), prof, desc)] += 1
print("solutions", total)
for k, v in sorted(stats.items(), key=lambda kv: -kv[1]): print(v, "lines", k[0], "profile", k[1], "|", k[2])
