"""Float probe (exploration): best symmetric averaged adversary for (5) at radius R.

Centers u carry probability pi_u and test densities nu_u; the pairing bound of Lemma 3 removes
every transfer from the average as soon as G[u,z] = pi_u nu_u(z) is symmetric. The averaged
excess is linear in the kernel, so its maximum over admissible kernels is a maximum over uniform
kernels U_w. This script minimizes (a smoothed) max_w of the averaged excess over symmetric
G >= 0 and pi > 0, on cells of size 1/D, starting from the pure hole adversary.
"""
import sys
import numpy as np
from scipy.optimize import minimize
from avg_obstruction import kernel_matrix, row_matrix
import avg_obstruction as AO

R = float(sys.argv[1])
D = int(sys.argv[2]) if len(sys.argv) > 2 else 40
AO.D = D
N = int(round(R * D))
ws = np.concatenate([[1e-4 / D], np.geomspace(0.3 / D, 0.08, 10), np.linspace(0.1, min(R, 3.0), 45)])   # 1e-4/D: the delta-kernel limit
Ms = [kernel_matrix(N, w) for w in ws]
Ls = [M * D for M in Ms]   # cell-averaged centre: lin term = (1/Delta) M nu
iu = np.triu_indices(N)


def unpack(x):
    S = np.zeros((N, N))
    S[iu] = x[:len(iu[0])]
    G = S + S.T - np.diag(np.diag(S))
    th = x[len(iu[0]):]
    pi = np.exp(th - th.max()); pi /= pi.sum()
    return G, pi


def values(G, pi):
    nu = G / pi[:, None]
    out, grads = [], []
    for M, L in zip(Ms, Ls):
        Mn = nu @ M
        q = np.einsum('ij,ij->i', Mn, nu)
        v = np.sum(pi * q) + np.sum(L * G) - 2 * G.sum() / D + R
        gG = 2 * Mn + L - 2.0 / D
        gpi = -q + R
        out.append(v); grads.append((gG, gpi))
    return np.array(out), grads


def objective(x, tau):
    G, pi = unpack(x)
    v, grads = values(G, pi)
    m = v.max()
    wts = np.exp((v - m) / tau); wts /= wts.sum()
    f = m + tau * np.log(np.sum(np.exp((v - m) / tau)))
    gG = sum(a * g[0] for a, g in zip(wts, grads))
    gpi = sum(a * g[1] for a, g in zip(wts, grads))
    gS = gG + gG.T - np.diag(np.diag(gG))
    gth = pi * (gpi - np.dot(pi, gpi))
    return f, np.r_[gS[iu], gth]


if __name__ == '__main__':
    h = 0.2
    k = np.arange(N)
    G0 = (np.abs(k[:, None] - k[None, :]) >= round(h * D)).astype(float) / N
    S0 = np.triu(G0)[iu]
    x = np.r_[S0, np.zeros(N)]
    print(f"R={R} D={D} start (hole h={h}): max_w = {values(*unpack(x))[0].max():.4f}", flush=True)
    bounds = [(0, None)] * len(S0) + [(None, None)] * N
    for tau in (0.01, 0.003, 0.001):
        res = minimize(objective, x, args=(tau,), jac=True, method='L-BFGS-B', bounds=bounds,
                       options=dict(maxiter=3000))
        x = res.x
        v = values(*unpack(x))[0]
        print(f"  tau={tau}: max_w = {v.max():.4f} at w={ws[v.argmax()]:.3f}", flush=True)
    G, pi = unpack(x)
    np.savez(f"adv_R{R}_D{D}.npz", G=G, pi=pi, ws=ws)
    nu = G / pi[:, None]
    print("  pi (by cell, x N):", np.round(pi * N, 2).tolist())
    print("  nu at middle center:", np.round(nu[N // 2], 2).tolist())
