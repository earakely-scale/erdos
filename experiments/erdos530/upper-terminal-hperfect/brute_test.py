# brute-force cross-check of bosescan_g at small q: enumerate all (c,v), c unit, image cB+v; compare WITNESS sets
import subprocess, sys, random
from math import gcd
q=int(sys.argv[1]); seed=int(sys.argv[2]); N=q*q-1
random.seed(seed)
y=sorted(random.sample(range(N),8))
out=subprocess.run(['./bosescan_g',str(q),'0','1','0',str(q)]+[str(t) for t in y]+['Bq.txt'],capture_output=True,text=True).stdout
B=[int(l) for l in open('Bq.txt')]; Bset=set(B)
res=[]
for a in range(8):
  for b in range(a+1,8):
    g=gcd((y[b]-y[a])%N,N)
    out=subprocess.run(['./bosescan_g',str(q),str(a),str(b),'0',str(q)]+[str(t) for t in y],capture_output=True,text=True).stdout
    got=set()
    for l in out.splitlines():
      if l.startswith('WITNESS'):
        f=dict(kv.split('=') for kv in l.split()[1:7]); got.add((int(f['c']),int(f['v'])))
    want=set()
    for c in range(1,N):
      if gcd(c,N)!=1: continue
      cB=set(c*s%N for s in B)
      for v in range(N):
        mk=[((t-v)%N) in cB for t in y]
        if mk[a] and mk[b] and sum(mk)>=4: want.add((c,v))
    summ=[l for l in out.splitlines() if l.startswith('slice') or l.startswith('same')]
    print(a,b,'g=',g,'got',len(got),'want',len(want),'OK' if got==want else 'MISMATCH', summ[-1] if summ else '')
    if got!=want: sys.exit(1)
