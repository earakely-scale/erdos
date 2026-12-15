"""Exact check of the 8-point witness for Erdos #1082 parts.ii in Z[sqrt3].
Points: (2,0),(0,2),(-2,0),(0,-2) and (+-(1+s), +-(1+s)), s = sqrt 3.
A number a + b s is stored as (a, b)."""
from itertools import combinations, permutations
XA=[2,0,-2,0,1,-1,-1,1]; XB=[0,0,0,0,1,-1,-1,1]
YA=[0,2,0,-2,1,1,-1,-1]; YB=[0,0,0,0,1,1,-1,-1]
def mul(p,q): return (p[0]*q[0]+3*p[1]*q[1], p[0]*q[1]+p[1]*q[0])
def sub(p,q): return (p[0]-q[0], p[1]-q[1])
P=[((XA[i],XB[i]),(YA[i],YB[i])) for i in range(8)]
def d2(i,j):
    dx=sub(P[i][0],P[j][0]); dy=sub(P[i][1],P[j][1])
    a=mul(dx,dx); b=mul(dy,dy); return (a[0]+b[0], a[1]+b[1])
assert len(set(P))==8
for i in range(8):
    ds={d2(j,i) for j in range(8) if j!=i}
    print(i, sorted(ds)); assert len(ds)==3
def nonzero(p):  # a + b s != 0  iff  a^2 != 3 b^2 (or both zero)
    return p[0]**2 != 3*p[1]**2
for i,j,k in permutations(range(8),3):
    c=sub(mul(sub(P[j][0],P[i][0]),sub(P[k][1],P[i][1])), mul(sub(P[k][0],P[i][0]),sub(P[j][1],P[i][1])))
    assert nonzero(c), (i,j,k,c)
print("OK: 8 distinct points, 3 distances from each, no three collinear; 8//2 = 4 > 3")
