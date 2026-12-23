"""REACHDENSE4 section 3: lift-flip (WalkSAT-style) repair at p ~ 0.805m, active k=3 row.

Image A(g, lam, d) through the two largest marks; extra marks 1 and 120 (zero FORCED conflicts in reachdense4.py).
Each round recomputes every conflict involving a mark under the current lifts (types as in ruzsa_repair.py, plus
core sites) and flips one double-lift element in each of a family of disjoint conflicts (prob. 0.8, seed 1).
Then the best assignment is repaired by deletion.  Run: python3 -IB reachdense4_flip.py [ratio rounds [a]]   (defaults 0.805 25 1, the committed log; about 25 s)
"""
import sys, random
sys.path.insert(0, ".")
import numpy as np, reachmob
from itertools import combinations
from ruzsa_marks import is_prime, primitive_root, power_table
from ruzsa_repair import Image
C,I,X,_,ell,L = reachmob.make_row(3, True)
m,M=ell**4,ell**8; need=-(-4*m//5); marks=sorted(I); Xs=set(X)
RATIO, ROUNDS, A_EXP = (float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1) if len(sys.argv) > 2 else (0.805, 25, 1)
p=int(RATIO*m)
while not is_prime(p): p-=1
n=p*(p-1)
pair=(6,7); extra=[marks[int(k)] for k in '0,1'.split(',')]
g=primitive_root(p); G=power_table(g,p); a=A_EXP
H=[int(G[(a*(y%(p-1)))%(p-1)]) for y in marks]
i,j=pair; lam=(marks[j]-marks[i])*pow(H[j]-H[i],-1,p)%p; d=(marks[i]-lam*H[i])%p
A=Image(p,a,lam,d)
res=np.where(A.res==0,n,A.res); dbl=res+n<=M
inside=[marks[k] for k in range(8) if (lam*H[k]+d-marks[k])%p==0]
prot=set(int(np.flatnonzero(res==y)[0]) for y in inside)
print("p",p,"inside",inside,"extra",extra,"slack",p-1+len(extra)-need)
rng=random.Random(1)
eps=np.zeros(p-1,dtype=np.int64)
E=np.arange(p-1)
def conflicts(eps):
    lift=res+eps*n
    order=np.argsort(lift); sl=lift[order]
    def lookup(t):
        t=np.asarray(t,dtype=np.int64); ii=np.minimum(np.searchsorted(sl,t),len(sl)-1)
        return np.where(sl[ii]==t,order[ii],-1)
    out=[]
    for y in extra:
        e,e2=A.diff_solve(y-lift)
        ok=e>=0; ee,ee2=np.maximum(e,0),np.maximum(e2,0)
        hit=ok&(y+lift[ee]==lift+lift[ee2])
        out+= [tuple(sorted({int(k),int(e[k]),int(e2[k])})) for k in np.flatnonzero(hit)]
        jj=lookup(2*y-lift); out+=[tuple(sorted({int(k),int(jj[k])})) for k in np.flatnonzero(jj>=0)]
        jj=lookup([y]); 
        if jj[0]>=0: out.append((int(jj[0]),))
    for y,z in combinations(extra+inside,2):
        if y in inside and z in inside: continue
        for t in (y+z-lift, lift+y-z, lift+z-y):
            jj=lookup(t); out+=[tuple(sorted({int(k),int(jj[k])})) for k in np.flatnonzero(jj>=0)]
    allm=extra+inside
    for y in allm:
        for z in allm:
            for w in allm:
                if (len({y,z,w})==3 or (y==z!=w)) and not {y,z,w}<=set(inside):
                    jj=lookup([y+z-w]); 
                    if jj[0]>=0: out.append((int(jj[0]),))
            if y!=z and not {y,z}<=set(inside):
                if (y+z)%2==0:
                    jj=lookup([(y+z)//2]); 
                    if jj[0]>=0: out.append((int(jj[0]),))
                jj=lookup([2*y-z]); 
                if jj[0]>=0: out.append((int(jj[0]),))
    for k in np.flatnonzero(np.isin(lift,list(Xs))): out.append((int(k),))
    return sorted(set(out))
best=None
for rnd in range(ROUNDS):
    cs=conflicts(eps)
    if best is None or len(cs)<best[0]: best=(len(cs),eps.copy())
    flipped=set()
    for c in cs:
        if flipped.intersection(c): continue
        cand=[k for k in c if dbl[k] and k not in prot]
        if cand and rng.random()<0.8:
            k=rng.choice(cand); eps[k]^=1; flipped.add(k)
    print("round",rnd,"conflicts",len(cs),"flips",len(flipped),flush=True)
eps=best[1]; cs=conflicts(eps)
used=set(); pk=0
for c in sorted(cs,key=len):
    if not used.intersection(c): used.update(c); pk+=1
freq={}
for c in cs:
    for k in c: freq[k]=freq.get(k,0)+1
rem=set()
for c in sorted(cs,key=len):
    if rem.intersection(c): continue
    cand=[k for k in c if k not in prot]; assert cand
    rem.add(max(cand,key=lambda k:freq[k]))
size=p-1-len(rem)+len(extra)
print("best conflicts",len(cs),"packing",pk,"deleted",len(rem),"|I|",size,"need",need,"ok",size>=need)
assert size < need and pk > p - 1 + len(extra) - need
print("ALL CHECKS PASSED")
