"""Exact check that STAB(C_n) = {x >= 0, x_i + x_{i+1} <= 1, sum x <= k} for n = 2k+1:
every vertex of the right-hand polytope (all choices of n linearly independent tight constraints,
solved in Fractions, kept if feasible) is a 0/1 vector, hence a stable set of C_n."""
import sys, itertools
from fractions import Fraction as Fr
if not __debug__: raise RuntimeError("run with assertions enabled")
n=int(sys.argv[1]); k=(n-1)//2
rows=[]  # (coeffs, rhs) for constraints coeffs.x <= rhs
for i in range(n): rows.append(([-1 if j==i else 0 for j in range(n)],0))
for i in range(n): rows.append(([1 if j in (i,(i+1)%n) else 0 for j in range(n)],1))
rows.append(([1]*n,k))
def solve(A,b):
    M=[[Fr(x) for x in r]+[Fr(bb)] for r,bb in zip(A,b)]
    m=len(M)
    for c in range(m):
        p=next((r for r in range(c,m) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]
        for r in range(m):
            if r!=c and M[r][c]!=0:
                f=M[r][c]/M[c][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][m]/M[i][i] for i in range(m)]
verts=set(); systems=0
for comb in itertools.combinations(range(len(rows)),n):
    systems+=1
    x=solve([rows[i][0] for i in comb],[rows[i][1] for i in comb])
    if x is None: continue
    if all(sum(c*xi for c,xi in zip(r,x))<=rhs for r,rhs in rows): verts.add(tuple(x))
assert all(xi in (0,1) for v in verts for xi in v), "fractional vertex"
for v in verts:
    S=[i for i in range(n) if v[i]==1]
    assert all((i+1)%n not in S for i in S)
print(f'C_{n}: {systems} systems, {len(verts)} vertices, all 0/1 stable sets: STAB(C_{n}) = edge + rank inequalities')
