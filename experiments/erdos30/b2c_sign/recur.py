# Check (numerically, m+40 digits) the exact identities derived in NOTES.md:
#  (i)  Re mu_n = (1/2)(1+1/m)^n, mu_n = sum_{w in R} (w^-n - conj(w)^n), 1<=n<=m
#  (ii) j g_j = sum_{k=1}^j (2 - c^k/2 + i nu_k) g_{j-k}, c=1+1/m, nu_k=Im mu_k, for 1<=j<=m-1
#  and report nu_k>0, nu increasing on 1..h-1.
import mpmath as mp, sys
from rows import roots, G
for m in map(int,sys.argv[1:]):
    mp.mp.dps=m+40; h=(m+1)//2; c=1+mp.mpf(1)/m
    rs=roots(m); R=[1/mp.conj(r) if k%2 else 1/r for k,r in enumerate(rs,1)]
    mu=[None]+[sum(w**(-n)-mp.conj(w)**n for w in R) for n in range(1,m)]
    e1=max(abs(mu[n].real-c**n/2) for n in range(1,m))
    g=G(m)
    e2=max(abs(j*g[j]-sum((2-c**k/2+1j*mu[k].imag)*g[j-k] for k in range(1,j+1))) for j in range(1,m))
    nu=[mu[k].imag for k in range(1,h)]
    print(m,"err(i)",mp.nstr(e1,3),"err(ii)",mp.nstr(e2,3),"nu>0",all(x>0 for x in nu),
          "nu incr",all(nu[i+1]>nu[i] for i in range(len(nu)-1)),"nu_1*m^2",mp.nstr(nu[0]*m*m,6) if nu else "")
