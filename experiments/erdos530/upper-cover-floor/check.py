"""Verify the coupled-shift allocation and dual certificates. Use OPENBLAS_NUM_THREADS=1."""
import argparse
import importlib.util
import json
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from runpy import run_path

import numpy as np

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "upper-smaller-k3"
spec = importlib.util.spec_from_file_location("coupled_shift_reference", PRIOR / "check.py")
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
COST = F(1, 250)
HEIGHT = base.HEIGHT
MASS_UNIT = 2**27
DEN = base.DEN


def read_rows(path):
    return json.loads(path.read_text())


class EndpointTable:
    """Two endpoint profiles on a common knot grid, one pair per signed distance band."""

    def __init__(self, row):
        self.lo, self.hi = row["lo"], row["hi"]
        knots = np.asarray(row["knots"], dtype=np.int64)
        bands = np.asarray(row["bands"], dtype=np.int64)
        heights = np.asarray(row["heights"], dtype=np.int64)
        last = len(knots) - 1
        self.radius = radius = int(knots[-1])
        assert knots[0] == bands[0] == 0 and radius > 0 and self.lo >= 2*radius
        assert np.all(np.diff(knots) > 0) and np.all(np.diff(bands) > 0)
        assert heights.shape == (2*len(bands), 2*last+1)
        assert np.all((heights >= 0) & (heights <= HEIGHT))
        self.band = 2*(np.searchsorted(bands, abs(base.DISP), "right")-1) + (base.DISP > 0)
        x = np.arange(radius+1, dtype=np.int64)
        a = np.searchsorted(knots, x, "right") - 1
        b = np.minimum(a+1, last)

        def interpolate(values):
            return values[:, a] + ((values[:, b]-values[:, a]) * (x-knots[a])
                                   // np.maximum(1, knots[b]-knots[a]))

        self.left = interpolate(np.column_stack((heights[:, :last], heights[:, -1])))
        self.right = interpolate(heights[:, last:])

        def extrema(values, operation):
            out = np.zeros((len(values), radius+1, radius+1), dtype=np.int16)
            for start in range(radius+1):
                out[:, start, start:] = operation.accumulate(values[:, start:], axis=1)
            return out

        self.left_max = extrema(self.left, np.maximum)
        self.right_min = extrema(self.right, np.minimum)

    def lower(self, centers, low, high):
        """Componentwise lower share, in units 1/(2 HEIGHT), for every overlap in the interval."""
        i, low, high = centers[:, None], low[:, None], high[:, None]
        j, r = i+base.DISP, self.radius
        own = np.where(i < r, self.left[self.band, np.minimum(i,r)],
                       self.right_min[self.band, np.clip(low-i,0,r), np.clip(high-i,0,r)])
        other = np.where(j < r, self.right[self.band, np.clip(j,0,r)],
                         self.left_max[self.band, np.clip(low-j,0,r), np.clip(high-j,0,r)])
        return np.where(j > high, 2*HEIGHT, HEIGHT+own-other)


def grid_at(R, s):
    grid = base.Grid(R)
    grid.score_factor = s * base.CHARGE / (2*HEIGHT)
    worst = int(base.WEIGHTS[0])*grid.score_factor.numerator*(2*HEIGHT)
    assert worst < 2**63
    assert worst//grid.score_factor.denominator + DEN*base.MESH*base.CHARGE < 2**63
    return grid


def verify_range(grid, table, lo, hi, margin):
    if grid.R==100 and hi-lo>350:
        from intervals import verify
        return verify(grid,table,lo,hi,margin,base)
    assert table.lo <= lo <= hi <= table.hi
    pending = [(i,max(lo,i),hi) for i in range(hi+1)]
    den = base.MASS_DEN * DEN * base.CHARGE**2
    covered = blocks = 0
    while pending:
        batch = pending[-48:]
        del pending[-len(batch):]
        centers, left, right = np.asarray(batch, dtype=np.int64).T
        scores = table.lower(centers,left,right)
        for (i,a,b), value in zip(batch,grid.bounds(centers,scores)):
            if value*margin.denominator > den*margin.numerator:
                covered += b-a+1
                blocks += 1
            else:
                if a == b:
                    raise ArithmeticError(f"Unproved center {i} at overlap {a}, R={grid.R}")
                mid = (a+b)//2
                pending.extend(((i,a,mid),(i,mid+1,b)))
    assert covered == (hi-lo+1)*(lo+hi+2)//2
    return covered, blocks


def load_witness(R):
    n = base.MESH*R+1
    with np.load(HERE/f"full-{R}.npz", allow_pickle=False) as data:
        d, a = data["mass_deltas"], data["mixture"]
    assert d.dtype == a.dtype == np.int32
    assert d.shape == ((n+1)//2,n) and a.shape == ((n+1)//2,)
    # The sum in either prefix run is evaluated in signed int64.
    assert int(np.max(np.abs(d.astype(np.int64)))) * n*n < 2**63
    u = d.cumsum(axis=0,dtype=np.int64).cumsum(axis=1,dtype=np.int64)
    u = np.vstack((u,u[-2::-1,::-1]))
    assert np.all((u >= 0) & (u <= MASS_UNIT))
    a = np.r_[a,a[-2::-1]].astype(np.int64)
    assert np.all(a>0)
    return u,a


def kernel_product(u):
    # The accepted box-product routine is linear. Splitting the charges keeps
    # both calls inside its checked input bound and their combination in int64.
    block = base.CHARGE
    assert int(u.max()) * DEN * base.MESH < 2**63
    return base.tent_product(u//block)*block + base.tent_product(u%block)


def full_dual(R):
    u,a = load_witness(R)
    P = kernel_product(u)
    # One normalized integer mass row per center. Floor the resulting joint
    # mass to a common denominator so the pairwise max is exact integer arithmetic.
    A = R-1
    rowsum = u.sum(1)
    assert np.all(rowsum > 0)
    scale = 2**24
    energy = F(0)
    cut = np.zeros_like(u)
    for i,row in enumerate(u):
        ai, si = int(a[i]), int(rowsum[i])
        energy += F(ai * A*A * sum(int(v)*int(w) for v,w in zip(row,P[i])), DEN*si*si)
        # Ceiling every flow gives an upper cost and hence a lower obstruction.
        numer = A*ai*scale
        cut[i] = [(int(v)*numer+si-1)//si for v in row]
    cost = 0
    for d in range(len(base.WEIGHTS)):
        g = int(base.WEIGHTS[d])
        if d == 0:
            term = sum(map(int,cut.diagonal()))
        else:
            term = 2*sum(map(int,np.maximum(cut.diagonal(d),cut.diagonal(-d))))
        cost += g*term
    total = sum(map(int,a))
    lower = (R*total-energy) * (DEN*scale) / cost
    places = 10**7
    floored = floor(lower*places)
    assert lower > {32:F("6.8083815"),100:F("6.6599506")}[R]
    print(f"R={R}: full-overlap dual s > {floored/places:.7f}", flush=True)
    frac=F(A*100000-1,A*100000)
    fixed=((R+COST)*total-frac**2*energy)*(DEN*scale)/(frac*cost)
    assert fixed > {32:F("6.8187031"),100:F("6.6700493")}[R]
    print(f"R={R}: reduced mass and target R+1/250 require s > "
          f"{floor(fixed*places)/places:.7f}",flush=True)
    return u,P


def full_primal(R, u, P, s, loss=F(0), margin=F(0), degree=False, fixed=False):
    n,C,A = len(u), MASS_UNIT,R-1
    assert C == 2**27 and 0 <= loss < A
    levels = []
    costs = []
    for row,product in zip(u,P):
        en = sum(int(x)*int(y) for x,y in zip(row,product))
        levels.append((R*DEN*C*C+en)//(2*A*DEN*C))
        costs.append(en-4*DEN*sum(int(x)**2 for x in row))
    # Levels and lower potentials are in units 1/C. The demands only select
    # shares; their complementary ratios need no accuracy assumption.
    levels = np.array(levels,dtype=np.int64)
    assert np.all((0 < levels) & (levels < 4*C))
    demand = np.maximum(0,levels[:,None]-P//DEN)
    assert np.array_equal(u[(n-1)//2],u[(n-1)//2,::-1])
    if degree or fixed:
        name="degree" if degree else "fixed"
        entry=read_rows(HERE/f"{name}-{R}.json")
        knots=np.array(entry["knots"],dtype=np.int64)
        adj=np.array(entry["adjust"],dtype=np.int64)
        assert len(adj)==len(knots) and np.max(abs(adj))<2**20
        assert knots[0]==0 and knots[-1]==n//2 and np.all(np.diff(knots)>0)
        dist=np.minimum(np.arange(n),np.arange(n)[::-1])
        left=np.searchsorted(knots,dist,"right")-1
        right=np.minimum(left+1,len(knots)-1)
        tilt=adj[left]+(adj[right]-adj[left])*(dist-knots[left])//np.maximum(1,knots[right]-knots[left])
    caps=(0,1,4,10,20,40,70,100,200,300) if degree else (0,)
    for i in range(n):
        start,stop=max(0,i-base.WIDTH),min(n,i+base.WIDTH+1)
        jj=np.arange(start,stop)
        first,second=demand[i,jj],demand[jj,i]
        den=np.where(first+second>0,first+second,2)
        num=np.where(first+second>0,first,1)
        w=base.WEIGHTS[abs(jj-i)].astype(object)
        den=den.astype(object)
        if degree or fixed:
            num=np.maximum(0,np.minimum(den*2**20,num.astype(object)*2**20+(tilt[i]-tilt[jj])*den))
            den=den*2**20
        # G-4I is positive semidefinite. Off the support the residual is
        # independent of the cap; sum that cost once with Python integers.
        residual=levels[i]-(P[i]//DEN-4*u[i])
        off=np.r_[residual[:start],residual[stop:]]
        outside=sum(int(v)**2 for v in np.maximum(0,off))
        base_value=2*(A-loss)*int(levels[i])/F(C)-F(costs[i],DEN*C*C)
        for c in caps:
            # Score is s*min(w,w*H+c/10000); floor only the local lower bound.
            znum=np.minimum(10000*w*den,10000*w*num+c*DEN*den)
            z=(C*s.numerator*znum//(s.denominator*DEN*10000*den)).astype(np.int64)
            terms=np.maximum(0,residual[start:stop]-z)
            square=outside+sum(int(t)**2 for t in terms)
            bound=base_value-F(square,4*C*C)-2*s*s*F(c,10000)
            if bound>R+margin:
                break
        else:
            raise ArithmeticError(f"Full-overlap center {i} fails at R={R}, s={s}")
    print(f"R={R}: full-overlap {'degree' if degree else 'allocation'} upper s={s}, "
          f"mass loss {loss}, excess > {margin}",flush=True)


class DisplacementTable:
    """Tabulated heights at a reference length, rescaled in the center index."""

    def __init__(self, heights, length):
        self.hi = self.lo = length
        m = len(heights)-1
        assert heights.dtype == np.uint16 and heights.shape == (m+1,len(base.DISP))
        assert np.all(heights <= 2048)
        which=(2*np.arange(length+1)*m+length)//(2*length)
        self.p=8*heights[which].astype(np.int64)

    def lower(self, centers, low, high):
        assert np.all(low==self.lo) and np.all(high==self.hi)
        j=centers[:,None]+base.DISP
        k=self.lo-j
        partner=self.p[np.clip(k,0,self.lo),np.arange(len(base.DISP))]
        return np.where(k<0,2*HEIGHT,HEIGHT+self.p[centers]-partner)


def tight(R, finite=False):
    n=16*R
    s={32:F(6971,1024),100:F(6819,1024)}[R]
    target=F(1,100000)
    if finite:
        s={32:F(27929,4096),100:F(6830,1024)}[R]
        target=COST
    original=read_rows(PRIOR/f"allocations-{R}.json")
    patches=read_rows(HERE/f"tight-{R}.json")
    end=read_rows(HERE/f"end-{R}.json")
    assert all(a["hi"]<b["lo"] for a,b in zip(patches,patches[1:]))
    assert all(0<=p["lo"]<=p["hi"]<n for p in patches)
    g=grid_at(R,s)
    pairs=blocks=0
    l=0
    overrides=read_rows(HERE/"short-100.json") if R==100 else {}
    with np.load(HERE/f"end-{R}.npz",allow_pickle=False) as data:
        while l<n:
            if str(l) in end:
                m=end[str(l)]
                hi=l
                table=DisplacementTable(data[f"l{m}"],l)
            else:
                src=next(e for e in original if e["lo"]<=l<=e["hi"])
                ext=next((e for e in patches if e["lo"]<=l<=e["hi"]),None)
                entry=ext or src
                hi=min(entry["hi"],n-1)
                table=(EndpointTable if ext else base.Allocation)(entry)
                cuts=[e["lo"] for e in patches]+list(map(int,end))+list(map(int,overrides))
                hi=min([hi]+[c-1 for c in cuts if c>l])
                if str(l) in overrides:
                    assert ext is None
                    hi=l
                    table=AdjustedTable(table,l,overrides[str(l)])
            count,visits=verify_range(g,table,l,hi,target)
            pairs+=count
            blocks+=visits
            l=hi+1
    assert pairs==n*(n+1)//2
    print(f"R={R}: all {pairs:,} proper-overlap cases, {blocks:,} intervals, s={s}",flush=True)


class AdjustedTable:
    def __init__(self, origin, length, changes):
        self.lo=self.hi=length
        ids=np.arange(length+1)
        self.shares=origin.lower(ids,0*ids+length,0*ids+length).astype(np.int64)
        seen=set()
        for i,k,delta in changes:
            assert 0<=i<k<=length and (i,k) not in seen
            seen.add((i,k))
            d=length-i-k+base.WIDTH
            assert 0<=d<len(base.DISP)
            self.shares[i,d]+=delta
            self.shares[k,d]-=delta
        assert np.all((self.shares>=0)&(self.shares<=2*HEIGHT))

    def lower(self,centers,low,high):
        assert np.all(low==self.lo) and np.all(high==self.hi)
        return self.shares[centers]


def rates(degree_bonus):
    prior = run_path(str(HERE.parent/"upper-threshold-k7"/"check.py"))
    k = F(31,32)
    finite_s = F(6971,1024) if degree_bonus else F("6.81")
    gamma = F(986539 if degree_bonus else 986540,10**6)
    q = (k/gamma)**2
    N = ceil(q*2**512)
    assert F(1,2)<q<1 and floor((N-1)/q)<2**512==floor(N/q) and N<=2**512
    residual, count, old_width, record, xmax = prior["costs"](N,q)
    assert residual[0]<F(-28,1000) and residual[1]<F(-171,1000)
    w0 = F(int(base.WEIGHTS[0]),DEN)
    error = (residual[2]+prior["GRID_MARGIN"])*w0/prior["W0"]
    assert 0 <= error < F(262,10**22)
    assert error+2*32*finite_s*F(3,100)/2**256 < F(1,100000)
    cut = prior["PASSES"][2]
    xi = prior["ROUNDING"]
    theta = 2*(cut.beta*cut.heavy/(cut.heavy**2-2*cut.beta))**2
    width = k+finite_s/32+theta+2*xi
    assert width == old_width-(prior["S"]-finite_s)/32
    assert finite_s/32+theta+xi < cut.beta
    degree, triples, quads = cut.degree,cut.triples,cut.quadruples
    ins = F(3*degree,triples) + F(3*triples+(2*degree+3)*3*degree,quads)
    assert ins < 1 and 32*(F(1,degree)+ins)/(1-ins)*prior["PASSES"][1].beta < F(1,10**5)
    cross = (width-1)/95
    lam0 = prior["LAMBDA0"]
    assert lam0 < cross < F(1,100)
    e = F(1,2**256)
    y = F(10003,10000)
    Ay = 1-q+q*y
    By = (1-q)**2+(1-(1-q)**2)*y
    assert Ay*Ay > By > Ay > 1
    def bracket(z):
        t=z-1
        assert 0 <= t <= F(1,1000)
        low=t-t*t/2+t**3/3-t**4/4
        return low,low+t**5/5
    for x,u in ((1-cross,width+e),(xmax,1+95*lam0+e)):
        assert x <= u <= 2*x and 0 <= record < k
        rate=(k-record)*bracket(y)[0]-(2*x-u)*bracket(Ay)[1]-(u-x)*bracket(By)[1]
        assert count < F(14012,10**13) < F(15427,10**13) < rate
    limiting_s=finite_s if degree_bonus else F("6.8084")
    b=(limiting_s-1)/32
    def H(z):
        return (1+b)*z-F(96,95)*b*z*z
    if degree_bonus:
        lo,hi=F("0.96427416538"),F("0.96427416540")
        low_gamma,high_gamma=F("0.98653261"),F("0.98653263")
    else:
        lo,hi=F("0.96427343655"),F("0.96427343658")
        low_gamma,high_gamma=F("0.98653299"),F("0.98653300")
    assert 1+b-2*F(96,95)*b>0 and H(lo)<k<H(hi)
    assert lam0 < b/95 < F(1,100) and hi+95*(1-lo)*lam0 < k
    assert low_gamma**2*hi < k*k < high_gamma**2*lo
    for R, cap, h, D, size in ((32,F(1,3),18,183,5),(100,F(1,10),12,49,2)):
        m=2**240
        cover_s={32:F("6.8189"),100:F("6.6703")}[R]
        assert (cover_s+F(1,1250))/R+F(1,m) <= cap
        assert R*(3*cap*(1+cap))**2 < F(h**4,1250)
        assert 32*size*R*F(1,2**30) < F(1,10**5)
        assert R*R*w0*(F(1,m)+F(2*D,2**30)) < COST
        assert cover_s-1+F(1,1250)+F(R,m) < {32:F("5.8198"),100:F("5.6712")}[R]
    print(f"Finite host coefficient {float(gamma):.6f}, limiting coefficient in "
          f"({float(low_gamma):.8f}, {float(high_gamma):.8f}).",flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--part",choices=("all","cover","dual","rates","tight"),default="all")
    parser.add_argument("--row",type=int,choices=(32,100))
    args=parser.parse_args()
    if args.part in ("all","rates"):
        rates(False)
        rates(True)
    for R in ([args.row] if args.row else [32,100]):
        if args.part in ("all","dual"):
            u,P=full_dual(R)
            full_primal(R,u,P,{32:F("6.8084"),100:F("6.66")}[R])
            full_primal(R,u,P,{32:F("6.8189"),100:F("6.6703")}[R],
                        F(1,100000),COST,fixed=True)
            full_primal(R,u,P,{32:F(6971,1024),100:F(6819,1024)}[R],
                        F(1,100000),F(1,100000),degree=True)
            if R==32:
                full_primal(R,u,P,F("6.81"),F(1,100000),F(1,100000))
        if args.part in ("all","tight"):
            tight(R)
        if args.part in ("all","cover"):
            tight(R,finite=True)


if __name__ == "__main__":
    main()
