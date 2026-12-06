"""Reuse the same exact tangent for many overlap intervals at one center."""
from fractions import Fraction as F

import numpy as np


def verify(grid, table, lo, hi, target, kernel):
    unit = 2**18
    C, den, s = kernel.CHARGE, kernel.DEN, grid.score_factor*(2*kernel.HEIGHT)/kernel.CHARGE
    offsets = kernel.DISP
    w = kernel.WEIGHTS[abs(offsets)]
    A = F(grid.R-1)-F(1,kernel.MASS_DEN)
    threshold = (grid.R+target)*4*unit**2
    # w*s*share*unit in the score product. Cancel powers first.
    factor = s*unit/(2*kernel.HEIGHT*den)
    assert int(w.max())*factor.numerator*(2*kernel.HEIGHT)<2**63
    def scores(h):
        return w*h*factor.numerator//factor.denominator

    def fits(centers, at):
        nodes=centers[:,None]+offsets
        ok=(nodes>=0)&(nodes<grid.node_count)
        rr,kk=np.nonzero(ok)
        z=np.zeros((len(centers),grid.node_count),dtype=np.int64)
        local=scores(table.lower(centers,at,at))
        z[rr,nodes[rr,kk]]=local[rr,kk]
        c=grid.propose(z/unit)
        P=kernel.tent_product(c)
        # unit divides C. These are lower bounds on the broad potentials.
        broad=P-4*den*c
        assert np.all(broad>=0)
        gfloor=broad//(den*(C//unit))
        level=(P//(den*(C//unit))+z).min(axis=1)
        assert np.all((level>0)&(level<4*unit))
        x=np.maximum(0,level[:,None]-gfloor)
        assert grid.node_count*(4*unit)**2<2**60
        out=[]
        for b,i in enumerate(centers):
            energy=sum(int(v)*int(p) for v,p in zip(c[b],broad[b]))
            base=(8*A.numerator*unit*int(level[b])//A.denominator
                  -(4*unit**2*energy+den*C*C-1)//(den*C*C)
                  -int(x[b]@x[b]))
            assert abs(base)<2**60
            loc=np.where(ok[b],x[b,np.clip(nodes[b],0,grid.node_count-1)],0)
            out.append((base,loc))
        return out

    # The local score only changes when an endpoint of the overlap enters its
    # support. Fit at representative distances, then bisect with these witnesses.
    bank=[[] for _ in range(hi+1)]
    for shift in (0,20,48,80,112,160,240,hi):
        for a in range(0,hi+1,64):
            centers=np.arange(a,min(a+64,hi+1),dtype=np.int64)
            at=np.clip(centers+shift,np.maximum(lo,centers),hi)
            new=fits(centers,at)
            for i,v in zip(centers,new):
                bank[i].append(v)
    bank_base=np.array([[v[0] for v in q] for q in bank],dtype=np.int64)
    bank_x=np.array([[v[1] for v in q] for q in bank],dtype=np.int64)
    bank_total=bank_base+(bank_x*bank_x).sum(axis=2)
    stack=[(i,max(lo,i),hi) for i in range(hi+1)]
    covered=blocks=0
    while stack:
        batch=stack[-96:]
        del stack[-len(batch):]
        centers,left,right=np.array(batch,dtype=np.int64).T
        z=scores(table.lower(centers,left,right))
        y=np.maximum(0,bank_x[centers]-z[:,None,:])
        v=(bank_total[centers]-(y*y).sum(axis=2)).max(axis=1)
        miss=[]
        for (i,a,b),value in zip(batch,v):
            if int(value)>threshold:
                covered+=b-a+1;blocks+=1
            elif a<b:
                m=(a+b)//2;stack.extend(((i,a,m),(i,m+1,b)))
            else:
                miss.append((i,a))
        if miss:
            ids,at=np.array(miss,dtype=np.int64).T
            z=scores(table.lower(ids,at,at))
            for (i,a),(zero,x),pay in zip(miss,fits(ids,at),z):
                y=np.maximum(0,x-pay)
                if zero+int(x@x)-int(y@y)<=threshold:
                    raise ArithmeticError(f"R={grid.R}, center {i}, overlap {a} fails")
                covered+=1;blocks+=1
    assert covered==(hi-lo+1)*(hi+lo+2)//2
    return covered,blocks
