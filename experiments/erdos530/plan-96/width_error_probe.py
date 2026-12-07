# Float/mpmath probe (not a proof) of W6 (paper (12)) at the fixed level L = 2^46.
from mpmath import mp, mpf, sqrt
mp.dps = 60
A = 401; L = mpf(2)**46; W0 = mpf(25)/8
def terms(m, R):
    J = 64*sqrt(m)*L**1.5; P = 2**16*m**1.5*sqrt(L); Q4 = A*m*L**3; V = 4*A*m*L**3
    H = mpf(2)**434*(m/mpf(2)**512)**(mpf(7)/8)
    e = W0*(3136*m*J/H**2 + 14*R*L/m*(1+300*J+8*H) + R**2/m**2*(48*P+100*Q4+2*V+A*m))
    return e, 2*14*m*J <= H**2, H >= 1
for k in [512, 513, 520, 600, 1024, 4096]:
    m = mpf(2)**k
    print(k, [(R, mp.nstr(terms(m, mpf(R))[0], 6), terms(m, mpf(R))[1]) for R in [12.5, 1000]])
f = 18*A/L; sigma = mpf(2)/25
print("lower side: 1/50 - 2(sigma/12 + 1000 f) =", 1/mpf(50) - 2*(sigma/12 + 1000*f))
print("sqrt(2V)/J coefficient check: sqrt(8*401)/64 =", sqrt(8*401)/64, " 2*sqrt(2*401)/64 =", 2*sqrt(2*401)/64)
print("P constant: sqrt(39*401^3) =", sqrt(39*mpf(401)**3), "<= 2^16 =", 2**16)
