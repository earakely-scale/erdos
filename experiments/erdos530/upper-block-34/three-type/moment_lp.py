"""Degree-4 moment feasibility for a saturated three-type system (grid LP, scipy/HiGHS, floating point).
The exact statement is the stored point checked by verify_moment_point.py; this script only explores the range
of the mass z on {alpha = 0} over a finer grid without symmetry.
Non-Z points: alpha=r>0, chi=u+iv, upsilon=-2u (R2), r^2=3-5u^2-v^2 (R1).
Z points: alpha=0, |chi|^2=3c, |ups|^2=3(1-c), chi*conj(ups)=3 sqrt(c(1-c)) e^{i th}."""
import numpy as np, sys
from scipy.optimize import linprog
pts = []   # each point: dict of moment values
def add(al, ch, up):
    pts.append((al, ch, up))
nu, nv = 41, 81
for u in np.linspace(-np.sqrt(0.6), np.sqrt(0.6), nu):
    for v in np.linspace(-np.sqrt(3), np.sqrt(3), nv):
        r2 = 3 - 5 * u * u - v * v
        if r2 > 1e-9:
            add(np.sqrt(r2), u + 1j * v, -2 * u + 0j)
nz0 = len(pts)
for c in np.linspace(0, 1, 41):
    for th in np.linspace(0, 2 * np.pi, 48, endpoint=False):
        add(0j, np.sqrt(3 * c) + 0j, np.sqrt(3 * (1 - c)) * np.exp(-1j * th))
al = np.array([p[0] for p in pts]); ch = np.array([p[1] for p in pts]); up = np.array([p[2] for p in pts])
c = np.conj
Aeq, beq, Aub, bub = [], [], [], []
def eq(vals, rhs):
    Aeq.append(np.real(vals)); beq.append(rhs)
    if np.max(np.abs(np.imag(vals))) > 1e-12:
        Aeq.append(np.imag(vals)); beq.append(0.0)
def ge(vals, rhs):      # real part >= rhs, imaginary part = 0
    Aub.append(-np.real(vals)); bub.append(-rhs)
    if np.max(np.abs(np.imag(vals))) > 1e-12:
        Aeq.append(np.imag(vals)); beq.append(0.0)
one = np.ones(len(pts))
eq(one, 1.0)
for m in (al, ch, up): eq(np.abs(m) ** 2, 1.0); eq(np.abs(m) ** 4, 5 / 3)
eq(np.abs(al * ch) ** 2, 2 / 3); eq(np.abs(al * up) ** 2, 2 / 3); eq(np.abs(ch * up) ** 2, 2 / 3)
eq(al * al * c(ch * ch), -1 / 3)      # (iii)
eq(al * al * c(ch * up), -1 / 3)      # (iv)
eq(al * ch * c(al * up), -1 / 3)      # (ii)
free = [al*al*c(up*up), ch*ch*c(up*up), al*al*c(al*ch), al*al*c(al*up), ch*ch*c(al*ch), ch*ch*c(al*up),
        ch*ch*c(ch*up), up*up*c(al*ch), up*up*c(al*up), up*up*c(ch*up), al*ch*c(ch*up), al*up*c(ch*up)]
for f in free: ge(f, -1 / 3)
eq(al * c(ch), 0.0); eq(al * c(up), 0.0); eq(ch * c(up), 0.0)   # pairwise intersections have at most one element
obj = np.zeros(len(pts)); obj[nz0:] = 1.0     # minimise / maximise the mass z on Z
for sgn in (1, -1):
    res = linprog(sgn * obj, A_ub=np.array(Aub), b_ub=np.array(bub), A_eq=np.array(Aeq), b_eq=np.array(beq),
                  bounds=(0, None), method='highs')
    print('min z' if sgn == 1 else 'max z', res.status, res.message[:60], (sgn * res.fun) if res.status == 0 else None)
