"""Float probe (exploration): kernel-free ceiling of the energy inequality (5) at radius R.

For each center u in [0,R] take the hole measure nu_u = 1 on {z in [0,R] : |z-u| >= h}. It is
symmetric in (u,z), so averaging (5) over all centers u (with the two tiny-shift maps +c, -c)
replaces every admissible transfer row by the kernel W itself (pairing bound of Lemma 3). The
averaged excess

  Phi_h(W) = (1/R) int_0^R [E_W(nu_u) + int W(z-u) nu_u(z) dz - 2|nu_u| + R] du

is linear in W, so its maximum over even, nonnegative, decreasing W of integral one is attained at
a uniform kernel U_w = 1_{|r|<w}/(2w).  Then beta(R) <= min_h max_w Phi_h(U_w) (pure adversary) and
<= min over mixtures p of max_w sum_h p_h Phi_h(U_w) (mixed adversary, solved as an LP).
Cells of size 1/D; the cell-pair overlap of U_w is exact, the center is the cell midpoint.
"""
import sys
import numpy as np
from scipy.optimize import linprog

D = int(sys.argv[2]) if len(sys.argv) > 2 else 120


def tent_cdf(x, dl):
    """int_{-dl}^{x} (dl-|s|) ds, clipped."""
    x = np.clip(x, -dl, dl)
    return np.where(x < 0, (x + dl) ** 2 / 2, dl * dl - (dl - x) ** 2 / 2)


def kernel_matrix(N, w):
    dl = 1.0 / D
    k = np.arange(N)
    ov = (tent_cdf(w - k * dl, dl) - tent_cdf(-w - k * dl, dl)) / (2 * w)   # cell pair energy
    idx = np.abs(k[:, None] - k[None, :])
    return ov[idx]


def row_matrix(N, w):
    """int over cell j of U_w(z - mid_i)."""
    dl = 1.0 / D
    k = np.arange(N)
    lo = (k[None, :] - k[:, None]) * dl - dl / 2
    hi = lo + dl
    return (np.clip(hi, -w, w) - np.clip(lo, -w, w)) / (2 * w)


def phi(R, w, Hs):
    N = int(round(R * D))
    M = kernel_matrix(N, w)
    Lr = row_matrix(N, w)
    k = np.arange(N)
    dist = np.abs(k[:, None] - k[None, :])
    out = []
    for H in Hs:
        Nu = (dist >= H).astype(float)            # row u = nu_u on cells
        E = np.einsum('ij,ij->i', Nu @ M, Nu)
        lin = np.einsum('ij,ij->i', Lr, Nu)
        mass = Nu.sum(1) / D
        out.append(float(np.mean(E + lin - 2 * mass + R)))
    return np.array(out)


if __name__ == '__main__':
    R = float(sys.argv[1])
    Hs = list(range(0, int(0.6 * D) + 1, max(1, D // 40)))
    ws = np.concatenate([np.geomspace(0.5 / D, 0.05, 8), np.linspace(0.06, min(R, 3.0), 60)])
    P = np.array([phi(R, w, Hs) for w in ws])     # rows w, cols h
    pure = P.max(0)
    j = int(pure.argmin())
    print(f"R={R} D={D}  pure: best h={Hs[j]/D:.3f}  max_w Phi={pure[j]:.4f} (argmax w={ws[P[:, j].argmax()]:.3f})")
    # mixed adversary: minimize v s.t. P p <= v, sum p = 1, p >= 0
    nh = len(Hs)
    c = np.r_[np.zeros(nh), 1.0]
    A = np.c_[P, -np.ones(len(ws))]
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(ws)), A_eq=[np.r_[np.ones(nh), 0.0]], b_eq=[1.0],
                  bounds=[(0, None)] * nh + [(None, None)], method='highs')
    p = res.x[:nh]
    sup = {round(Hs[i] / D, 3): round(p[i], 3) for i in range(nh) if p[i] > 1e-6}
    print(f"   mixed: value {res.x[-1]:.4f}  support {sup}")
    print(f"   implied slope >= {2 / res.x[-1]:.3f}")
