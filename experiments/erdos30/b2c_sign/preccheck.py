# Recompute beta_n at two precisions (m+40 and 2m+80 digits) and report the max difference
# relative to min Im beta_n (n>=1): a sanity check that the sweep's signs are not rounding artefacts.
import mpmath as mp, sys
from betasweep import beta
for m in map(int,sys.argv[1:]):
    h=(m+1)//2
    mp.mp.dps=m+40; b1=beta(m,h)
    mp.mp.dps=2*m+80; b2=beta(m,h)
    d=max(abs(x-y) for x,y in zip(b1,b2)); mi=min(x.imag for x in b2[1:])
    print(m,"maxdiff",mp.nstr(d,3),"minIm",mp.nstr(mi,5),"ratio",mp.nstr(d/mi,3),flush=True)
