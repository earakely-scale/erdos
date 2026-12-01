# Refit c_inf from the logged c(N) values (RESULTS.md).  Usage: python3 refit.py 2800=0.97761
import numpy as np,sys
d={100:0.98274,200:0.98708,300:0.98746,500:0.98611,700:0.98496,1000:0.98328,1400:0.98153,2000:0.97955}
for a in sys.argv[1:]:
    n,c=a.split('=');d[int(n)]=float(c)
def fit(pts,nt):
    N=np.array([p[0] for p in pts],float);y=np.array([p[1] for p in pts])
    X=np.column_stack([N**(-0.25*i) for i in range(nt)])
    c,*_=np.linalg.lstsq(X,y,rcond=None);r=y-X@c;dof=max(len(y)-nt,1);s2=r@r/dof
    return c,np.sqrt(np.diag(s2*np.linalg.inv(X.T@X))),np.sqrt(s2)
P=sorted(d.items())
def pred(pts,nt,N):
    c,_,_=fit(pts,nt);return sum(c[i]*N**(-0.25*i) for i in range(nt))
P0=[p for p in P if p[0]<=2000]
print("pred N=2800 from N<=2000: 2term %.5f 3term %.5f 4term %.5f"%tuple(pred(P0,k,2800) for k in (2,3,4)))
print("pred N=2000 from N<=1400: 2term %.5f 3term %.5f 4term %.5f"%tuple(pred([p for p in P if p[0]<=1400],k,2000) for k in (2,3,4)))
for nmin in (100,200,300,500):
  for nt in (2,3,4):
    pts=[p for p in P if p[0]>=nmin]
    if len(pts)<=nt: continue
    c,se,rms=fit(pts,nt); print("Nmin=%d terms=%d c_inf=%.4f se=%.4f rms=%.1e"%(nmin,nt,c[0],se[0],rms))
pts=[p for p in P if p[0]>=100]
print("3-term leave-one-out:",["%.4f"%fit([q for q in pts if q!=p],3)[0][0] for p in pts])
