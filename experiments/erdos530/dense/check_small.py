"""Brute-force cross-check of maxsidon on 150 random instances, m <= 22.
Usage: python3 check_small.py ./maxsidon   (prints bad 0 on success)"""
import random, itertools, subprocess, sys
def sidon(S,m):
    ds=[(a-b)%m for a in S for b in S if a!=b]
    return len(ds)==len(set(ds))
def sidon2(S,m):
    s=list(S)
    for a in s:
     for b in s:
      for c in s:
       for d in s:
        if (a+b-c-d)%m==0 and not ((a==c and b==d) or (a==d and b==c)): return False
    return True
random.seed(1); lines=[]; truth=[]
for t in range(150):
    m=random.randint(3,22); D=sorted(random.sample(range(m),random.randint(1,m)))
    best=0
    for r in range(len(D),0,-1):
        if any(sidon2(c,m) for c in itertools.combinations(D,r)): best=r;break
    truth.append(best); lines.append(f"{m} {len(D)} "+" ".join(map(str,D)))
    assert all(sidon(c,m)==sidon2(c,m) for c in itertools.combinations(D,min(3,len(D))))
out=subprocess.run([sys.argv[1]],input="\n".join(lines)+"\n",capture_output=True,text=True).stdout.split("\n")
bad=0
for l,t,o in zip(lines,truth,out):
    f=o.split(); m=int(f[0]); b=int(f[2]); S=list(map(int,f[4:]))
    if b!=t or not sidon2(S,m) or not set(S)<=set(map(int,l.split()[2:])): bad+=1; print(l,t,o)
print("bad",bad)
