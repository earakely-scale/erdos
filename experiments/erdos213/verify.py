from fractions import Fraction as F
from math import isqrt
from itertools import combinations
d=22270; D=2002
raw=[(0, 0), (991905800, 0), (381580880, 1083360), (146898160, -8237280), (352319360, -4769280), (642851060, -8237280), (522540360, -18641280)]
pts=[(F(X,2*d),F(Y,2*d)) for X,Y in raw]   # point = (a, b*sqrt(D))
for p in pts: print(p[0], p[1], "* sqrt(%d)"%D)
dists=[]
for (i,p),(j,q) in combinations(enumerate(pts),2):
    Q=(p[0]-q[0])**2+D*(p[1]-q[1])**2
    assert Q.denominator==1; k=isqrt(Q.numerator); assert k*k==Q; dists.append((i,j,k))
print("dists",dists)
# collinearity: det = sqrt(D) * ((a2-a1)(b3-b1)-(a3-a1)(b2-b1))
for a,b,c in combinations(range(7),3):
    (x1,y1),(x2,y2),(x3,y3)=pts[a],pts[b],pts[c]
    assert (x2-x1)*(y3-y1)-(x3-x1)*(y2-y1)!=0
# concyclic: circumcenter of first 3, compare 4th; coordinates (a, b*s). center (u, v*s): |p-c|^2 = (a-u)^2 + D (b-v)^2
for q in combinations(range(7),4):
    (x1,y1),(x2,y2),(x3,y3),(x4,y4)=[pts[i] for i in q]
    # 2(x2-x1)u + 2D(y2-y1)v = (x2^2+D y2^2)-(x1^2+D y1^2)
    A=[[2*(x2-x1),2*D*(y2-y1)],[2*(x3-x1),2*D*(y3-y1)]]
    rhs=[x2**2+D*y2**2-x1**2-D*y1**2, x3**2+D*y3**2-x1**2-D*y1**2]
    det=A[0][0]*A[1][1]-A[0][1]*A[1][0]; assert det!=0
    u=(rhs[0]*A[1][1]-rhs[1]*A[0][1])/det; v=(A[0][0]*rhs[1]-A[1][0]*rhs[0])/det
    r2=(x1-u)**2+D*(y1-v)**2
    assert (x4-u)**2+D*(y4-v)**2!=r2
print("all 35 triples non-collinear, all 35 quadruples non-concyclic, 21 integer distances; max", max(k for *_,k in dists))
