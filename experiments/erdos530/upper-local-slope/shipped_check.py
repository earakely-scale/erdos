"""Consistency check (floats): the shipped slope2/slope3 kernel satisfies (5) at beta = 2721/10000
for n >= 300 (upper-slope-floor 2.1), so every averaged adversary must give it an excess of at
least 0.2721. Evaluates Phi(W_shipped) for the adversaries saved by opt_adversary.py.

W_shipped = a*T_{1/240} + sum_k (w_k/1024) T_{k/240}, a = 287/1024, where T_kappa is the tent of
half-width kappa and integral one (linear interpolation of d*K_r on the mesh d = 240), and
T_kappa = int_0^kappa U_w (2w/kappa^2) dw.
"""
import sys
import numpy as np
from exact_ceiling import load, q_coeffs   # noqa: F401  (load gives the same rounded adversary)


def coeffs(path):
    G, pi = load(path)
    N = len(pi)
    D = int(path.split('_D')[1].split('.npz')[0])
    R = N / D
    Gf = np.array([[float(x) for x in row] for row in G])
    pf = np.array([float(x) for x in pi])
    C = R - 2.0 / D * Gf.sum()
    a = np.zeros(N)
    k = np.arange(N)
    dist = np.abs(k[:, None] - k[None, :])
    for c in range(N):
        outer = np.outer(Gf[c], Gf[c]) / pf[c] / D
        a += np.bincount(dist.ravel(), weights=outer.ravel(), minlength=N)
        a += np.bincount(np.abs(c - k), weights=Gf[c], minlength=N)
    return C, a, D, N


def q(kk, om):
    def tau(x):
        x = np.clip(x, -1, 1)
        return np.where(x < 0, (x + 1) ** 2 / 2, 1 - (1 - x) ** 2 / 2)
    return tau(om) - tau(-om) if kk == 0 else tau(om - kk)


def A_uniform(a, om):
    return sum(a[k] * q(k, om) for k in range(len(a)) if a[k]) / (2 * om)


def A_tent(a, kappa_om):
    w = np.linspace(kappa_om / 4000, kappa_om, 4000)
    vals = A_uniform(a, w) * 2 * w / kappa_om ** 2
    return np.trapz(vals, w)


if __name__ == '__main__':
    for path in sys.argv[1:]:
        C, a, D, N = coeffs(path)
        parts = [(287 / 1024, 1 / 240)] + [(w / 1024, k / 240) for k, w in
                                            ((42, 54), (108, 99), (132, 89), (156, 332), (192, 163))]
        phi = C + sum(m * A_tent(a, kap * D) for m, kap in parts)
        print(f"{path}: Phi(W_shipped) = {phi:.5f}  (must be >= 0.2721 where the shipped dual certifies)")
