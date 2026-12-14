"""Exact enumeration of all generic maximum-a-weight rules (a > 0) on a named graph G (graphs.py: C<n> cycle,
A<n> antihole). Same method as ../cmax/enum_rules.py (t-788385d4bd), which it generalizes from cycles to any graph
of graphs.py: DFS over subsets X (by size); at X choose the argmax maximal independent subset S and keep the
constraint w_a(S) >= w_a(T) + 1 for every other maximal T of X, with a >= 1 (scale-free strictness).
Feasibility by LP (HiGHS). Every leaf is certified by a rational point checked exactly, and every pruned
branch by a rational Farkas certificate checked exactly, so the enumeration is complete.
Output: JSON list of the rules up to the dihedral symmetry of G (rule = list f[X] over bitmasks X), plus counts.
Usage: python3 enum_rules_g.py A7 rules_A7.json"""
import sys, os, itertools, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from graphs import graph
if not __debug__: raise RuntimeError("run with assertions enabled")
name=sys.argv[1]; out=sys.argv[2]
n,adj,_,_,syms=graph(name)
I=[m for m in range(1<<n) if all(not(m>>u&1 and adj[u]&m) for u in range(n))]
def maximal_in(X):
    c=[S for S in I if not S&~X]
    return [S for S in c if not any(T!=S and (T&S)==S for T in c)]
order=sorted(range(1<<n),key=lambda X:(bin(X).count('1'),X))
MX={X:maximal_in(X) for X in order}
branch=[X for X in order if len(MX[X])>1]
vec=lambda S:np.array([(S>>u)&1 for u in range(n)],dtype=float)
ncert=0
def farkas(rows):
    # {r.a <= -1 for r in rows, a >= 1} is infeasible iff some y >= 0, y != 0 has sum_i y_i r_i >= 0
    # componentwise (Farkas). Find y by LP, rationalize, and check it exactly.
    R=np.array(rows); m=len(rows)
    res=linprog(np.zeros(m),A_ub=-R.T,b_ub=np.zeros(n),A_eq=np.ones((1,m)),b_eq=[1],bounds=[(0,None)]*m,method='highs-ds')
    assert res.status==0, "no Farkas certificate found"
    supp=[i for i in range(m) if res.x[i]>1e-12]          # a basic solution has small support
    y={i:Fr(float(res.x[i])).limit_denominator(10**6) for i in supp}
    assert y and all(v>0 for v in y.values())
    assert all(sum(y[i]*int(rows[i][u]) for i in supp)>=0 for u in range(n)), "Farkas certificate fails exactly"
def lp(rows):
    global ncert
    if not rows: return np.ones(n)
    A=np.array(rows); b=-np.ones(len(rows))
    r=linprog(np.zeros(n),A_ub=A,b_ub=b,bounds=[(1,None)]*n,method='highs')
    if r.status==0: return r.x
    farkas(rows); ncert+=1   # every pruned branch is certified infeasible in exact arithmetic
    return None
leaves=[]; nlp=0; t0=time.time()
def dfs(i,rows,x,choice):
    global nlp
    if i==len(branch):
        leaves.append((x.copy(),dict(choice))); return
    X=branch[i]
    for S in MX[X]:
        new=[-(vec(S)-vec(T)) for T in MX[X] if T!=S]   # -(w(S)-w(T)) <= -1
        if all(-(r@x)>=1-1e-9 for r in new): y=x
        else:
            nlp+=1; y=lp(rows+new)
            if y is None: continue
        choice[X]=S
        dfs(i+1,rows+new,y,choice)
        del choice[X]
dfs(0,[],np.ones(n)*1.0,{})
print('branching X',len(branch),'LP calls',nlp,'pruned branches with exact Farkas certificates',ncert,'leaves',len(leaves),'time',round(time.time()-t0),flush=True)
def full_rule(choice):
    return tuple(choice.get(X, MX[X][0]) for X in range(1<<n))
rules=set()
for x,choice in leaves:
    a=[Fr(round(xi*1000),1000) for xi in x]
    assert all(ai>0 for ai in a)
    for X in branch:   # exact check: rational point realizes this choice strictly
        S=choice[X]; wS=sum(a[u] for u in range(n) if S>>u&1)
        for T in MX[X]:
            if T!=S: assert wS>sum(a[u] for u in range(n) if T>>u&1)
    rules.add(full_rule(choice))
assert len(rules)==len(leaves)
def perm_rule(f,perm):
    mp=lambda m: sum(1<<perm[v] for v in range(n) if m>>v&1)
    g=[0]*(1<<n)
    for X in range(1<<n): g[mp(X)]=mp(f[X])
    return tuple(g)
canon={min(perm_rule(f,p) for p in syms) for f in rules}
print('generic max-a rules',len(rules),'up to dihedral symmetry of',name,len(canon),flush=True)
json.dump([list(f) for f in sorted(canon)],open(out,'w'))
