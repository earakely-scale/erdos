# nu_n = 2 sum_k (-1)^(k+1) sinh(n A_k) sin(n theta_k); print nu at n ~ x m for several m
import mpmath as mp, sys
from rows import roots
xs=[0.1,0.2,0.3,0.4,0.45]
for m in map(int,sys.argv[1:]):
    mp.mp.dps=m+40; rs=roots(m)
    def nu(n): return 2*sum((-1)**(k+1)*mp.sinh(-n*mp.log(abs(r)))*mp.sin(n*mp.arg(r)) for k,r in enumerate(rs,1))
    print(m, [ (round(x*m), mp.nstr(nu(round(x*m)),5)) for x in xs], "nu_1*m^2", mp.nstr(nu(1)*m*m,6))
