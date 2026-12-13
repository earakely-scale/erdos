# Targeted #105 gap-5 test: A = a 10/6 config C plus k points chosen from the intersection points of C's lines.
import sys, itertools, re
from math import gcd
def norm(v):
    g=0
    for c in v: g=gcd(g,abs(c))
    v=tuple(c//g for c in v)
    for c in v:
        if c: return tuple(-x for x in v) if c<0 else v
def cross(a,b): return norm((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]))
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def lines_of(A):
    L={}
    for p,q in itertools.combinations(A,2):
        l=cross(p,q)
        L.setdefault(l,set()).update([p,q])
    return L
def coverable(A,NB):
    L=lines_of(A); Ls=list(L)
    if any(sum(1 for l in Ls if p in L[l])>NB for p in A): return False
    Aset=set(A); cands={}
    for l,m in itertools.combinations(Ls,2):
        X=cross(l,m)
        if X in Aset: continue
        mk=frozenset(i for i,u in enumerate(Ls) if dot(u,X)==0)
        if len(mk)>=2: cands[mk]=X
    cl=sorted(cands,key=len,reverse=True); mp=len(cl[0]) if cl else 1
    def cov(unc,b):
        if not unc: return True
        if b==0 or len(unc)>b*mp: return False
        L0=min(unc)
        for c in cl:
            if L0 in c and cov(unc-c,b-1): return True
        return cov(unc-{L0},b-1)
    return cov(frozenset(range(len(Ls))),NB)
C=[tuple(map(int,t.split(','))) for t in re.findall(r'\(([-\d,]+)\)',sys.argv[1])]
L=lines_of(C)
pool=set()
for l,m in itertools.combinations(list(L),2):
    X=cross(l,m)
    if X not in C: pool.add(X)
pool=sorted(pool); print("config",len(C),"lines",len(L),"closure pool",len(pool))
assert coverable(C,6)
for k in (1,2):
    hits=0
    for add in itertools.combinations(pool,k):
        if coverable(C+list(add),len(C)+k-5):
            hits+=1; print("FOUND gap5", C+list(add)); 
    print("k",k,"checked",len(list(itertools.combinations(pool,k))),"hits",hits, flush=True)
