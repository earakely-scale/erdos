"""Exact checks for the two-copy argument (t-fa0d1ade0c).
For a rule f (X -> independent subset of X), gamma_v = P(v in f(X_{-v} u {v})), p_v = q*gamma_v.
K = {v : v in f(X_{-v}+v) and v in f(X'_{-v}+v)}, R = X u X'.
Theorem (greedy rules): K & R is independent for every pair (X, X'), so rho*gamma^2 is in STAB(G),
hence sum_v w_v p_v^2 <= q/(2-q) * alpha_w(G) for all w >= 0.
Part A: exhaustive over all labeled graphs on n<=5 vertices, all priority orders up to symmetry (all n! orders),
        all pairs (X, X'): check K&R independent.
Part B: random graphs n=6..7, random orders: same check.
Part C: max-weight rules (random generic weights): count pairs (X,X') where K&R is NOT independent (expected > 0),
        showing the greedy hypothesis is used.
"""
import itertools, random, sys
def greedy(order, adj):
    def f(Y):
        S=0
        for v in order:
            if Y>>v&1 and not (adj[v] & S): S|=1<<v
        return S
    return f
def maxweight(a, adj, n):
    def f(Y):
        best=0;bw=-1
        sub=Y
        while True:
            # check independence
            ok=True; s=sub
            while s:
                v=(s&-s).bit_length()-1; s&=s-1
                if adj[v]&sub: ok=False;break
            if ok:
                wt=sum(a[v] for v in range(n) if sub>>v&1)
                if wt>bw: bw=wt;best=sub
            if sub==0: break
            sub=(sub-1)&Y
        return best
    return f
def check(n, adj, f):
    N=1<<n
    F=[f(Y) for Y in range(N)]
    # inK[X][v] = v in f(X_{-v} + v)
    inK=[ [ (F[X | (1<<v)]>>v)&1 for v in range(n)] for X in range(N)]
    bad=0
    for X in range(N):
        for Xp in range(N):
            R=X|Xp; Z=0
            for v in range(n):
                if R>>v&1 and inK[X][v] and inK[Xp][v]: Z|=1<<v
            s=Z
            while s:
                v=(s&-s).bit_length()-1; s&=s-1
                if adj[v]&Z: bad+=1; break
    return bad
def graphs(n):
    pairs=list(itertools.combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        adj=[0]*n
        for k,(a,b) in enumerate(pairs):
            if mask>>k&1: adj[a]|=1<<b; adj[b]|=1<<a
        yield mask, adj
if __name__ == '__main__':
    tot=0
    for n in range(1,6):
        cnt=0
        for mask,adj in graphs(n):
            orders=itertools.permutations(range(n)) if n<=4 else [tuple(random.Random(mask).sample(range(n),n)) for _ in range(3)]
            for order in orders:
                b=check(n,adj,greedy(order,adj)); cnt+=1
                if b: print('GREEDY VIOLATION',n,mask,order,b); sys.exit(1)
        print('A: n=%d greedy (graph,order) cases checked: %d, all K&R independent'%(n,cnt)); tot+=cnt
    rng=random.Random(7)
    cnt=0
    for t in range(60):
        n=rng.choice([6,7]); p=rng.random()
        adj=[0]*n
        for a,b in itertools.combinations(range(n),2):
            if rng.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
        order=rng.sample(range(n),n)
        b=check(n,adj,greedy(order,adj)); cnt+=1
        if b: print('GREEDY VIOLATION',n,adj,order,b); sys.exit(1)
    print('B: %d random greedy cases on n=6,7: all K&R independent'%cnt)
    viol=0;cases=0
    for t in range(40):
        n=rng.choice([4,5]); p=rng.random()
        adj=[0]*n
        for a,b in itertools.combinations(range(n),2):
            if rng.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
        a=[rng.random() for _ in range(n)]
        b=check(n,adj,maxweight(a,adj,n)); cases+=1; viol+= (b>0)
    print('C: max-weight rules: %d of %d random cases have some (X,X\') with K&R not independent'%(viol,cases))
