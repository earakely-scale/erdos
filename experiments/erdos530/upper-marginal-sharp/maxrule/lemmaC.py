# Test Lemma C: E alpha_w(H_q) <= alpha_w(H) * (1-(1-q)^(w(H)/alpha_w(H))) on all labeled graphs n<=6 (unit weights)
# Floating-point ratios within 1e-9 of 1 are equality cases (e.g. edgeless graphs), not violations.
# and random weights. Report worst ratio LHS/RHS.
import itertools, random, sys
def alpha_table(n, adj, w):
    # adj: list of bitmasks; returns list A[S] = max weight independent subset of S
    A=[0.0]*(1<<n)
    for S in range(1,1<<n):
        v=(S & -S).bit_length()-1
        rest=S & ~(1<<v)
        a=A[rest]; b=w[v]+A[rest & ~adj[v]]
        A[S]=a if a>b else b
    return A
def test(n, adj, w, qs):
    A=alpha_table(n,adj,w); full=(1<<n)-1; al=A[full]; W=sum(w); y=W/al
    pc=[bin(S).count('1') for S in range(1<<n)]
    out=[]
    for q in qs:
        E=sum(A[S]*q**pc[S]*(1-q)**(n-pc[S]) for S in range(1<<n))
        R=al*(1-(1-q)**y)
        out.append(E/R)
    return out
qs=[0.01,0.1,0.3,0.5,0.7,0.9,0.99]
worst=[(0,None)]*len(qs)
for n in range(2,7):
    pairs=list(itertools.combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        adj=[0]*n
        for k,(a,b) in enumerate(pairs):
            if mask>>k&1: adj[a]|=1<<b; adj[b]|=1<<a
        r=test(n,adj,[1.0]*n,qs)
        for i,x in enumerate(r):
            if x>worst[i][0]: worst[i]=(x,(n,mask))
    print('n=',n,'unit worst', ['%.5f'%x for x,_ in worst]); sys.stdout.flush()
print('unit worst graphs', [g for _,g in worst])
random.seed(3)
worstw=[(0,None)]*len(qs)
for trial in range(20000):
    n=random.randint(2,7); p=random.random()
    adj=[0]*n
    for a,b in itertools.combinations(range(n),2):
        if random.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
    w=[random.choice([random.random(), random.randint(1,4), 1.0]) for _ in range(n)]
    r=test(n,adj,w,qs)
    for i,x in enumerate(r):
        if x>worstw[i][0]: worstw[i]=(x,(n,adj,w))
print('weighted worst', ['%.5f'%x for x,_ in worstw])
for i,(x,g) in enumerate(worstw):
    if x>1+1e-9: print('VIOLATION q=',qs[i],x,g)
