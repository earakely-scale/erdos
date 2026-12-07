# Float probe (not a proof): normalized log of the IndepTail bound for the 24/25 plan.
from mpmath import mp, mpf, log, sqrt
mp.dps = 50
d = mpf(163)/2000; q = 1 - d; eta = mpf(1)/10**9
sigma = mpf(2)/25; s = mpf(25)/2; lam0 = mpf(1)/1000
L = mpf(2)**46; rho = 18/L; A0 = 401; f = rho*A0
kappa = 1 - sigma
print("keep - (23/24)^2 =", (1-d-eta) - (mpf(23)/24)**2)
print("s*delta =", s*d)
mean = f + q*max(1+(s*d-1)*sigma, 1+mpf(10)**-6+s*d*lam0)
print("mean bound, kappa - mean =", mean, kappa-mean)
reflog = rho*A0*(1-log(rho))
m0 = mpf(2)**512
logM = 2*log(m0)  # log M = 2 log m
p0 = (3240000*logM/(sigma*m0))**(mpf(1)/3)
covlog = (2*p0*m0+1)*logM/m0
print("refinement rate", reflog, "cover rate", covlog)
def worst(y):
    A = 1-q+q*y; B = (1-q)**2+(1-(1-q)**2)*y
    a1 = log(A**2/B); a2 = log(B/A)
    t = kappa - f
    best = None
    N = 4000
    for i in range(N+1):
        x = (1-sigma-f) + (mpf(1)+mpf(10)**-6-(1-sigma-f))*i/N
        lam = max(lam0, min(sigma, 1-x))
        n = x + s*lam
        v = -t*log(y) + x*a1 + n*a2
        if best is None or v > best[0]: best = (v, x)
    return best
for y in ['1.001', '1.005', '1.008', '1.01', '1.012', '1.015', '1.02']:
    w = worst(mpf(y))
    print(y, "worst vertex rate", mp.nstr(w[0],8), "at x", mp.nstr(w[1],8), "total", mp.nstr(w[0]+reflog+covlog,8))
