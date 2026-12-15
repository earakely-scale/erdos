import sys, itertools
from math import isqrt
from collections import defaultdict
fn, d, want = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
G=defaultdict(list)
for line in open(fn):
    c,r,s=map(int,line.split()); G[c].append((r,s))
def run(D, tri):
    P=[(0,0),(2*d*d,0)]
    for r,s in tri:
        H=(d+r+s)*(-d+r+s)*(d-r+s)*(d+r-s); m=isqrt(H//D); assert m*m*D==H
        X=d*d+r*r-s*s; P.append((X,m)); P.append((X,-m))
    n=len(P)
    def adj(i,j):
        dx=P[i][0]-P[j][0]; dy=P[i][1]-P[j][1]; Q=dx*dx+D*dy*dy; q=isqrt(Q); return q*q==Q and q%(2*d)==0
    nb=[set() for _ in range(n)]
    for i in range(2,n):
        for j in range(i+1,n):
            if adj(i,j): nb[i].add(j); nb[j].add(i)
    def col(a,b,c):
        (x1,y1),(x2,y2),(x3,y3)=P[a],P[b],P[c]; return (x2-x1)*(y3-y1)-(x3-x1)*(y2-y1)==0
    def det(m):
        if len(m)==1: return m[0][0]
        return sum((-1)**j*m[0][j]*det([r[:j]+r[j+1:] for r in m[1:]]) for j in range(len(m)))
    def cyc(q): return det([[P[i][0]**2+D*P[i][1]**2,P[i][0],P[i][1],1] for i in q])==0
    def ok(S,v):
        return all(not col(a,b,v) for a,b in itertools.combinations(S,2)) and all(not cyc((a,b,c,v)) for a,b,c in itertools.combinations(S,3))
    res=[]
    def dfs(S,cand):
        if len(S)==want: res.append(list(S)); return True
        if len(S)+len(cand)<want: return False
        for v in sorted(cand):
            if v<=max(S[2:],default=1): continue
            if ok(S,v) and dfs(S+[v], cand & nb[v]): return True
        return False
    dfs([0,1], set(i for i in range(2,n) if len(nb[i])>=want-3))
    return [[P[i] for i in S] for S in res]
cs=[c for c in G if len(G[c])>=want-2]
print(len(cs),"classes",flush=True)
for c in sorted(cs,key=lambda c:-len(G[c])):
    r=run(c,G[c])
    if r: print("FOUND D=",c,r,flush=True)
print("done")
