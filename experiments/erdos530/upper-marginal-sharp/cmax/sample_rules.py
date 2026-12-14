"""Numerical illustration only: sample random weights a (three distributions) and count the distinct
maximum-a-weight rules found on C_n. Shows that sampling misses rules that enum_rules.py finds exactly.
Usage: python3 sample_rules.py n samples seed"""
import random, sys, itertools, time
if not __debug__: raise RuntimeError("run with assertions enabled")
n=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3]))
adj=[0]*n
for i in range(n):
    j=(i+1)%n; adj[i]|=1<<j; adj[j]|=1<<i
I=[m for m in range(1<<n) if all(not(m>>u&1 and adj[u]&m) for u in range(n))]
sub={X:[S for S in I if not S&~X] for X in range(1<<n)}
rules=set(); t0=time.time()
for t in range(N):
    m=t%3
    if m==0: a=[random.random() for _ in range(n)]
    elif m==1: a=[random.expovariate(1)**3 for _ in range(n)]
    else: a=[10**random.uniform(-2,2) for _ in range(n)]
    f=tuple(max(sub[X],key=lambda S:sum(a[v] for v in range(n) if S>>v&1)) for X in range(1<<n))
    rules.add(f)
    if (t+1)%5000==0: print(t+1,len(rules),round(time.time()-t0),flush=True)
