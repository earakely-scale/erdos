# For odd m: Taylor coefficients beta_n (n<h=(m+1)/2) of B(z)=prod_{w in R}(z-1/conj w)/(z-w).
# Reports min Re, min Im (n>=1) and whether all beta_n lie in the closed first quadrant.
import mpmath as mp, sys
from rows import roots
def beta(m,N):
    rs=roots(m)
    R=[1/mp.conj(r) if k%2 else 1/r for k,r in enumerate(rs,1)]
    s=[mp.mpc(1)]+[mp.mpc(0)]*(N-1)
    for w in R:
        a=1/mp.conj(w)
        u=[a*s[n]-(s[n-1] if n else 0) for n in range(N)]   # (a - z) s
        t=[];prev=mp.mpc(0)
        for n in range(N):                                   # divide by (w - z)
            prev=(u[n]+prev)/w; t.append(prev)
        s=t
    return s
if __name__=="__main__":
  lo,hi=int(sys.argv[1]),int(sys.argv[2])
  for m in range(lo,hi+1,2):
      mp.mp.dps=m+40; h=(m+1)//2
      b=beta(m,h)
      mr=min(x.real for x in b); mi=min(x.imag for x in b[1:]) if h>1 else 0
      print(m, mp.nstr(m*b[0].real,10), mp.nstr(mr,5), mp.nstr(mi,5), mr>0 and mi>0, flush=True)
