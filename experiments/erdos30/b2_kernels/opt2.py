"""Free symmetric kernels: p^(r) = softmax of m/2 free logits (mirrored), lam = softmax.
Exact gradient of a*b by the envelope theorem (QP multipliers from the LDP/NNLS solve)."""
import sys, json, time
import numpy as np
from scipy.optimize import minimize
from hz import blocks, solve_qp_fast

EPS = 1e-7

def unpack(theta, K, m):
    h = (m + 1) // 2
    Z = theta[:K * h].reshape(K, h)
    ps, J = [], []
    for r in range(K):
        z = np.concatenate([Z[r], Z[r][: m // 2][::-1]])   # symmetric logits
        e = np.exp(z - z.max()); p = e / e.sum()
        ps.append((1 - EPS) * p + EPS / m)     # floor keeps the dual Hessian nonsingular
    zl = np.concatenate([[0.0], theta[K * h:]])
    lam = np.exp(zl - zl.max()); lam /= lam.sum()
    return ps, lam

def value_grad(theta, K, m, L):
    h = (m + 1) // 2; B = L * m
    ps, lam = unpack(theta, K, m)
    val, ws, mu, mc = solve_qp_fast(ps, lam, L)
    a = m * sum(l * p @ p for l, p in zip(lam, ps))
    b = 1 + 2 * (val / m - L)
    g = np.zeros_like(theta)
    dlam = np.zeros(K)
    for r in range(K):
        p, w, l = ps[r], ws[r], lam[r]
        W = np.concatenate([w, np.ones(m)])
        # d val / d p_i  = - l * sum_q mu_q W[q+i]
        dv_dp = -l * np.array([mu @ W[i:i + B + 1] for i in range(m)])
        da_dp = 2 * m * l * p
        dJ_dp = da_dp * b + a * (2 / m) * dv_dp
        # through mirror + softmax
        q = (p - EPS / m) / (1 - EPS)             # the softmax itself
        gz = (1 - EPS) * q * (dJ_dp - dJ_dp @ q)
        gh = gz[:h].copy(); gh[: m // 2] += gz[m - 1 - np.arange(m // 2)]
        g[r * h:(r + 1) * h] = gh
        M, t = blocks(p, L)
        dval_dl = w @ w - mu @ (M @ w + t)
        da_dl = m * p @ p
        dlam[r] = da_dl * b + a * (2 / m) * dval_dl
    # lam softmax with first logit fixed at 0
    sl = lam * (dlam - dlam @ lam)
    g[K * h:] = sl[1:]
    return a * b, g

def run(K, m, L, seeds=6, init=None):
    rng = np.random.default_rng(1000 * K + 7 * m + L)
    h = (m + 1) // 2
    best = None
    x = (np.arange(h) + 0.5) / m
    for s in range(seeds):
        th = []
        for r in range(K):
            wdt = rng.uniform(0.2, 1.0)        # centred bump of random width
            th.append(-((x - 0.5) / (0.5 * wdt)) ** 2 * rng.uniform(0.5, 3) + 0.1 * rng.normal(size=h))
        th = np.concatenate(th + [rng.normal(0, .5, K - 1)])
        if init is not None and s == 0: th = init
        r = minimize(value_grad, th, args=(K, m, L), jac=True, method='L-BFGS-B',
                     options=dict(maxiter=5000, maxcor=30, ftol=1e-15, gtol=1e-10))
        if best is None or r.fun < best.fun: best = r
    return best

if __name__ == '__main__':
    K, m, L = map(int, sys.argv[1:4]); seeds = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    t = time.time(); r = run(K, m, L, seeds)
    ps, lam = unpack(r.x, K, m)
    print(json.dumps(dict(K=K, m=m, L=L, ab=r.fun, sqrt_ab=r.fun ** .5, lam=lam.tolist(),
                          ps=[p.tolist() for p in ps], secs=round(time.time() - t, 1))), flush=True)
