# Check: every inside root v of G_m satisfies v^(m/2) * sqrt(m+1-m v) = -1
# (arg v taken in (0, 2pi), principal sqrt), while the other roots of P_m in the disk give +1.
import mpmath as mp, sys
from rows import roots
for m in map(int,sys.argv[1:]):
    mp.mp.dps=m+40
    def phi(z):
        t=mp.arg(z)
        if t<0: t+=2*mp.pi
        return mp.exp(m/2*(mp.log(abs(z))+1j*t))*mp.sqrt(m+1-m*z)
    rs=roots(m)
    ins=[r if k%2 else mp.conj(r) for k,r in enumerate(rs,1)]
    out=[mp.conj(r) if k%2 else r for k,r in enumerate(rs,1)]
    print(m,"max|phi(v)+1| over G's inside roots:",mp.nstr(max(abs(phi(v)+1) for v in ins),3),
          " max|phi(r)-1| over the others:",mp.nstr(max(abs(phi(v)-1) for v in out),3))
