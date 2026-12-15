"""[numerical] Sampling estimate of the number of generic maximum-a-weight rules on a named graph (graphs.py),
used only for the cost estimate of NOTES.md §6 (nothing is proved from it). Draws N random weight vectors a
(a third each uniform, exponential and log-normal floats, seed 1), computes the rule f_a on every branching subset,
and prints the number of distinct rules, how many were seen once (f1) and twice (f2), and the Chao1 estimate.
Usage: python3 sample_count.py A9 60000   (N >= 30000, a multiple of 30000 is used)"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from graphs import graph
if len(sys.argv) != 3 or not sys.argv[2].isdigit() or int(sys.argv[2]) < 30000: sys.exit(__doc__)
name=sys.argv[1]; N=int(sys.argv[2])
n,adj,I,alpha,syms=graph(name)
def maximal_in(X):
    c=[S for S in I if not S&~X]
    return [S for S in c if not any(T!=S and (T&S)==S for T in c)]
order=sorted(range(1<<n),key=lambda X:(bin(X).count('1'),X))
MX={X:maximal_in(X) for X in order}
branch=[X for X in order if len(MX[X])>1]
print(name,'branching',len(branch), 'max choices', max(len(MX[X]) for X in branch))
rng=np.random.default_rng(1)
from collections import Counter; seen=Counter()
for dist in range(3):
  for rep in range(N//3//10000):
    if dist==0: A=rng.random((10000,n))+1e-9
    elif dist==1: A=rng.exponential(size=(10000,n))
    else: A=np.exp(rng.normal(size=(10000,n))*2)
    cols=[]
    for X in branch:
        M=np.array([[(S>>u)&1 for u in range(n)] for S in MX[X]],dtype=float)
        cols.append(np.argmax(A@M.T,axis=1))
    R=np.stack(cols,axis=1).astype(np.int8)
    for r in R: seen[r.tobytes()]+=1
  f1=sum(1 for v in seen.values() if v==1); f2=sum(1 for v in seen.values() if v==2); print('dist',dist,'samples',sum(seen.values()),'distinct',len(seen),'f1',f1,'f2',f2,'chao1',len(seen)+f1*f1//(2*max(f2,1)),flush=True)
