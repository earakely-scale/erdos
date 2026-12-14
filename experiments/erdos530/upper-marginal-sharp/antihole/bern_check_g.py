"""Exact Bernstein check of the inequality  sum_v w_v rho_v gamma_v^2 <= K  on a named graph G (graphs.py), where
(w, K) is the last inequality of extra_ineqs(G): the rank inequality (w = 1, K = alpha) for C<n> and A<n>, the odd-wheel
inequality (w = 1 on the rim, k on the hub, K = k) for W<n>. Checked for every rule in a JSON file written by enum_rules_g.py (generic max-a rules up to symmetry),
over the whole box pi in [0,1]^n. Same method and code as ../cmax/bern_check.py (t-788385d4bd), which only knew
cycles: P = K - sum_v rho_v gamma_v^2 has degree <= 2 in each variable; its Bernstein coefficients are computed
exactly (Fractions) and the box is bisected (de Casteljau) until every sub-box has all coefficients >= 0.
A negative vertex coefficient is a genuine violation (it is a value of P).
Usage: python3 bern_check_g.py A7 rules.json [K as a fraction, e.g. 19/10 for the negative control]"""
import sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np
from graphs import graph, extra_ineqs
if not __debug__: raise RuntimeError("run with assertions enabled")
name=sys.argv[1]; n,adj,I,alpha,_=graph(name)
wts,k=extra_ineqs(name)[-1]; assert all(x>=0 for x in wts)
rules=[tuple(f) for f in json.load(open(sys.argv[2]))]
assert all(len(f)==1<<n for f in rules)
# every rule picks an independent subset of X that is maximal in X (a max-a rule with a > 0 does)
for f in rules:
    for X in range(1<<n):
        S=f[X]; assert S&~X==0 and S in I
        assert all(adj[u]&S for u in range(n) if X>>u&1 and not S>>u&1), "not maximal"
if len(sys.argv)>3: k=Fr(sys.argv[3])
print('graph',name,'n',n,'weights',wts,'K',k,'rules',len(rules),flush=True)
# ---- Bernstein ----
# represent a polynomial of degree <=2 in each of n vars on box by array shape (3,)*n of Fractions (Bernstein coeffs)
def gamma_bern1(f,v):
    # multilinear in vars != v: Bernstein degree-1 coeffs = vertex values; shape (2,)*n with axis v of size 1
    shp=[2]*n; shp[v]=1
    g=np.empty(shp,dtype=object)
    for idx in itertools.product(*[range(s) for s in shp]):
        Y=sum(1<<u for u in range(n) if u!=v and idx[u]==1)
        g[idx]=Fr(1 if f[Y|1<<v]>>v&1 else 0)
    return g
def elevate(arr,axis):
    # degree d -> d+1 along axis
    d=arr.shape[axis]-1
    out_shape=list(arr.shape); out_shape[axis]=d+2
    out=np.empty(out_shape,dtype=object)
    for i in range(d+2):
        sl_out=[slice(None)]*arr.ndim; sl_out[axis]=i
        acc=None
        for j,c in ((i-1,Fr(i,d+1)),(i,Fr(d+1-i,d+1))):
            if 0<=j<=d:
                sl=[slice(None)]*arr.ndim; sl[axis]=j
                term=arr[tuple(sl)]*c
                acc=term if acc is None else acc+term
        out[tuple(sl_out)]=acc
    return out
def mul1(p,q,axis):
    # product of two degree-1 (along axis) Bernstein arrays -> degree 2: b0=p0q0, b1=(p0q1+p1q0)/2, b2=p1q1
    def s(a,i):
        sl=[slice(None)]*a.ndim; sl[axis]=i; return a[tuple(sl)]
    out_shape=list(p.shape); out_shape[axis]=3
    out=np.empty(out_shape,dtype=object)
    def put(i,val):
        sl=[slice(None)]*out.ndim; sl[axis]=i; out[tuple(sl)]=val
    put(0,s(p,0)*s(q,0)); put(1,(s(p,0)*s(q,1)+s(p,1)*s(q,0))*Fr(1,2)); put(2,s(p,1)*s(q,1))
    return out
def poly_P(f):
    tot=None
    for v in range(n):
        g=gamma_bern1(f,v)
        # square: degree 1 -> 2 in every var != v. Squaring a multilinear poly: do it via full product expansion
        # Use vertex-value trick: g^2 Bernstein deg (2,..,2) = tensor product of mul1 along each axis applied jointly.
        sq=square_multilinear(g,v)
        # rho_v along axis v: coeffs (0,1,1); sq has axis v size 1
        rho=np.array([Fr(0),Fr(1),Fr(1)],dtype=object)
        shp=[1]*n; shp[v]=3
        term=sq*rho.reshape(shp)*wts[v]
        tot=term if tot is None else tot+term
    return np.full((3,)*n,Fr(k),dtype=object)-tot
def square_multilinear(g,v):
    # g has shape 2 on axes != v, 1 on v. g^2 Bernstein degree 2 on those axes:
    # coefficient at multi-index e (e_u in 0..2) = average over splits: b_e = sum_{i+j=e} prod_u binom(1,i_u)binom(1,j_u)/binom(2,e_u) g_i g_j
    axes=[u for u in range(n) if u!=v]
    out=np.empty([3 if u!=v else 1 for u in range(n)],dtype=object)
    vals={}
    for idx in itertools.product(*[range(2) if u!=v else range(1) for u in range(n)]):
        vals[idx]=g[idx]
    for e in itertools.product(*[range(3) if u!=v else range(1) for u in range(n)]):
        acc=Fr(0); cnt=0
        # choices for each axis with e_u==1: (i,j)=(0,1) or (1,0), each weight 1/2
        ones=[u for u in axes if e[u]==1]
        for bits in itertools.product((0,1),repeat=len(ones)):
            i=list(e); j=list(e)
            for u in axes:
                if e[u]==0: i[u]=0;j[u]=0
                elif e[u]==2: i[u]=1;j[u]=1
            for b,u in zip(bits,ones):
                i[u]=b; j[u]=1-b
            acc+=vals[tuple(i)]*vals[tuple(j)]
        out[e]=acc*Fr(1,2**len(ones))
    return out
def split(arr,axis):
    # de Casteljau at 1/2 for degree 2 along axis
    def s(i):
        sl=[slice(None)]*arr.ndim; sl[axis]=i; return arr[tuple(sl)]
    b0,b1,b2=s(0),s(1),s(2)
    m01=(b0+b1)*Fr(1,2); m12=(b1+b2)*Fr(1,2); m=(m01+m12)*Fr(1,2)
    L=np.stack([b0,m01,m],axis=axis); R=np.stack([m,m12,b2],axis=axis)
    return L,R
def verify(P,maxdepth=40):
    stack=[(P,0,0)]; boxes=0; deep=0
    while stack:
        arr,depth,ax=stack.pop(); boxes+=1
        mn=min(arr.flat)
        if mn>=0: continue
        # negative value at a box corner (vertex coeff) => genuine violation
        corners=[arr[c] for c in itertools.product((0,2),repeat=n)]
        if min(corners)<0: return False,boxes,'corner violation'
        if depth>=maxdepth: return None,boxes,'depth cap'
        deep=max(deep,depth+1)
        # split along axis with most negative mass: choose axis cyclically
        L,R=split(arr,ax)
        stack.append((L,depth+1,(ax+1)%n)); stack.append((R,depth+1,(ax+1)%n))
    return True,boxes,deep
import random
random.seed(7)
def direct(f,pi):
    tot=Fr(0)
    for v in range(n):
        g=Fr(0)
        for Y in range(1<<n):
            if Y>>v&1: continue
            pr=Fr(1)
            for u in range(n):
                if u==v: continue
                pr*= pi[u] if Y>>u&1 else 1-pi[u]
            if f[Y|1<<v]>>v&1: g+=pr
        tot+=wts[v]*pi[v]*(2-pi[v])*g*g
    return k-tot
from math import comb
def bern_eval(P,pi):
    tot=Fr(0)
    for e in itertools.product(range(3),repeat=n):
        b=P[e]
        for u in range(n):
            b*=comb(2,e[u])*pi[u]**e[u]*(1-pi[u])**(2-e[u])
        tot+=b
    return tot
ok_all=True
for t,f in enumerate(rules):
    P=poly_P(f)
    if t%max(1,len(rules)//20)==0:
        for _ in range(2):
            pi=[Fr(random.randint(0,20),20) for _ in range(n)]
            assert bern_eval(P,pi)==direct(f,pi), "Bernstein self-test failed"
        # Remark of NOTES §2: the Bernstein coefficient at e is the split-averaged k - |K cap R|
        for _ in range(3):
            e=tuple(random.randint(0,2) for _ in range(n))
            ones=[u for u in range(n) if e[u]==1]; both=sum(1<<u for u in range(n) if e[u]==2)
            acc=Fr(0)
            for bits in itertools.product((0,1),repeat=len(ones)):
                X=both|sum(1<<u for b,u in zip(bits,ones) if b==1)
                Xp=both|sum(1<<u for b,u in zip(bits,ones) if b==0)
                KR=sum(wts[v] for v in range(n) if e[v]>=1 and f[(X&~(1<<v))|1<<v]>>v&1 and f[(Xp&~(1<<v))|1<<v]>>v&1)
                acc+=k-KR
            assert P[e]==acc/2**len(ones), "split-average identity failed"
        print('rule',t,'Bernstein self-test at 2 random rational points: equal; split-average identity at 3 random e: equal',flush=True)
    res,boxes,info=verify(P)
    print('rule',t,'result',res,'boxes',boxes,'maxdepth',info,flush=True)
    if res is not True: ok_all=False
print('ALL VERIFIED' if ok_all else 'NOT ALL VERIFIED')
sys.exit(0 if ok_all else 1)
