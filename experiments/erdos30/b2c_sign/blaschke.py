# Check: G_m(z) = C * p(z) * prod_{w in R} (z - 1/conj(w))/(z - w), p(z)=sum (m-j) z^j,
# R = {1/conj(r_k): k odd} U {1/r_k: k even}  (the roots of p that G_m lacks).
# Also check the "odd-index" description of the inside roots of G_m.
import mpmath as mp, sys
from rows import roots, G
m=int(sys.argv[1]); mp.mp.dps=m+40
rs=roots(m); g=G(m)
R=[1/mp.conj(r) if k%2 else 1/r for k,r in enumerate(rs,1)]
# coefficients of p*B by series: B as power series to order m+5
N=m+5
ser=[mp.mpc(1)]+[mp.mpc(0)]*(N-1)
for w in R:
    a=1/mp.conj(w)
    # (z-a)/(z-w) = (a - z)/(w - z) = (a/w - z/w) * sum (z/w)^n
    t=[ (a/w if n==0 else 0) - (1/w if n==1 else 0) for n in range(N)]
    geo=[(1/w)**n for n in range(N)]
    f=[sum(t[i]*geo[n-i] for i in range(n+1)) for n in range(N)]
    ser=[sum(ser[i]*f[n-i] for i in range(n+1)) for n in range(N)]
p=[mp.mpf(m-j) for j in range(m)]
pb=[sum(p[i]*ser[n-i] for i in range(min(n,m-1)+1)) for n in range(N)]
C=g[0]/pb[0]
print("max|G - C p B| over coeffs:", mp.nstr(max(abs((g[n] if n<m else 0)-C*pb[n]) for n in range(N)),5))
# inside roots of G: v_k ; their angle index j = round(m*arg/2pi) mod m
js=sorted(int(mp.nint(m*mp.arg(r if k%2 else mp.conj(r))/(2*mp.pi)))%m for k,r in enumerate(rs,1))
print("angle indices of inside roots:", js[:10], "... all odd:", all(j%2 for j in js))
