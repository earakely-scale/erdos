"""For a rule f, x_v = rho*gamma_v^2 (rho = q(2-q)). The clique-constant Lemma 1 for this rule and all w
holds iff x in STAB(G) iff LP max{ sum w x : w>=0, w(I)<=1 for all maximal independent I } <= 1.
Test max-weight rules with random generic weights on random graphs (n<=7) at several q."""
import itertools, random, sys
from scipy.optimize import linprog
from greedy_check import maxweight
def gammas(n, adj, f, q):
    N=1<<n; F=[f(Y) for Y in range(N)]
    g=[0.0]*n
    for v in range(n):
        others=[u for u in range(n) if u!=v]
        for X in range(N):
            if X>>v&1: continue
            k=bin(X).count('1')
            if (F[X|(1<<v)]>>v)&1: g[v]+=q**k*(1-q)**(n-1-k)
    return g
def maximal_indep(n, adj):
    res=[]
    for S in range(1,1<<n):
        ok=all(not(adj[v]&S) for v in range(n) if S>>v&1)
        if not ok: continue
        if all((S>>u&1) or (adj[u]&S) for u in range(n)): res.append(S)
    return res
def lpval(n, adj, x):
    I=maximal_indep(n,adj)
    A=[[1.0 if S>>v&1 else 0.0 for v in range(n)] for S in I]
    r=linprog([-xi for xi in x],A_ub=A,b_ub=[1.0]*len(I),bounds=[(0,None)]*n,method='highs')
    return -r.fun
rng=random.Random(11)
for q in [0.05,0.2,0.5,0.8]:
    rho=q*(2-q); worst=0; wcase=None
    for t in range(150):
        n=rng.choice([4,5,6]); p=rng.random()
        adj=[0]*n
        for a,b in itertools.combinations(range(n),2):
            if rng.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
        a=[rng.random()**rng.choice([1,3]) for _ in range(n)]
        g=gammas(n,adj,maxweight(a,adj,n),q)
        val=lpval(n,adj,[rho*gi*gi for gi in g])
        if val>worst: worst=val; wcase=(n,adj,a)
    print('q=%.2f max-weight rules: max LP value of rho*gamma^2 over STAB = %.6f'%(q,worst)); sys.stdout.flush()
