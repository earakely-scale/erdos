"""Dense Mehrotra predictor-corrector interior-point method for the
cosine LP used by delsarte_lp.py.

    min  -sum(x)   s.t.  A x <= b,  0 <= x <= 1,
    A[j, d-1] = -2 cos(2 pi d theta_j),  d = 1..n.

The normal matrix A^T D A (D diagonal) is a Toeplitz-plus-Hankel matrix:
    (A^T D A)[d, d'] = 2 (f(|d - d'|) + f(d + d')),
    f(e) = sum_j D_j cos(2 pi e theta_j),
so one iteration costs O(n * m) for f plus an n x n Cholesky, instead of
the O(m n^2) a generic solver spends on the dense matrix.  This is what
makes N = 2000 feasible in minutes.  The method returns the primal x, the
row duals y >= 0 (so that d(max sum x)/db_j = y_j) and the objective.
"""
import numpy as np
from scipy.linalg import cho_factor, cho_solve


def solve(thetas, n, b, tol=1e-9, max_iter=200):
    th = np.asarray(thetas, float)
    m = len(th)
    d = np.arange(1, n + 1)
    A = -2.0 * np.cos(2 * np.pi * np.outer(th, d))          # m x n
    E = np.cos(2 * np.pi * np.outer(np.arange(0, 2 * n + 1), th))  # (2n+1) x m
    bb = np.full(m, float(b)) if np.isscalar(b) else np.asarray(b, float)
    c = -np.ones(n)
    u = np.ones(n)
    I, J = np.meshgrid(d, d, indexing="ij")
    dif = np.abs(I - J)
    sm = I + J

    x = 0.5 * u
    s = np.maximum(bb - A @ x, 1.0)
    w = u - x
    y = np.ones(m) / m
    z = np.ones(n)
    v = np.ones(n)
    nc = 2 * n + m                     # number of complementarity pairs
    bnorm = 1 + np.linalg.norm(bb)
    cnorm = 1 + np.linalg.norm(c)

    def step_len(val, dval):
        neg = dval < 0
        if not neg.any():
            return 1.0
        return min(1.0, float(np.min(-val[neg] / dval[neg])))

    best = (np.inf, None)
    for it in range(max_iter):
        r_d = c + A.T @ y - z + v
        r_p = A @ x + s - bb
        r_u = x + w - u
        mu = (s @ y + x @ z + w @ v) / nc
        pobj = c @ x
        dobj = -bb @ y - u @ v
        gap = abs(pobj - dobj) / (1 + abs(pobj))
        merit = max(gap, np.linalg.norm(r_p) / bnorm,
                    np.linalg.norm(r_d) / cnorm, np.linalg.norm(r_u))
        if merit < best[0]:
            best = (merit, (x.copy(), y.copy(), -pobj, it), it)
        if merit < tol:
            break
        # ill-conditioning stall: mu has collapsed or no progress lately
        if mu < 1e-15 or it - best[2] > 8:
            break
        Dg = y / s
        f = E @ Dg
        H = 2.0 * (f[dif] + f[sm])
        H[np.diag_indices(n)] += z / x + v / w
        try:
            L = (np.linalg.cholesky(H), True)
        except np.linalg.LinAlgError:
            H[np.diag_indices(n)] += 1e-10 * np.max(np.diag(H))
            L = (np.linalg.cholesky(H), True)

        def newton(r_sy, r_xz, r_wv):
            rhs = (-r_d - A.T @ ((-r_sy + y * r_p) / s) - r_xz / x
                   - (-r_wv + v * r_u) / w)
            dx = cho_solve(L, rhs, check_finite=False)
            ds = -r_p - A @ dx
            dy = (-r_sy - y * ds) / s
            dz = (-r_xz - z * dx) / x
            dw = -r_u - dx
            dv = (-r_wv - v * dw) / w
            return dx, ds, dy, dz, dw, dv

        # predictor
        dx, ds, dy, dz, dw, dv = newton(s * y, x * z, w * v)
        ap = min(step_len(x, dx), step_len(s, ds), step_len(w, dw))
        ad = min(step_len(y, dy), step_len(z, dz), step_len(v, dv))
        mu_aff = ((s + ap * ds) @ (y + ad * dy) + (x + ap * dx) @ (z + ad * dz)
                  + (w + ap * dw) @ (v + ad * dv)) / nc
        sigma = (mu_aff / mu) ** 3
        # corrector
        dx, ds, dy, dz, dw, dv = newton(s * y + ds * dy - sigma * mu,
                                        x * z + dx * dz - sigma * mu,
                                        w * v + dw * dv - sigma * mu)
        ap = 0.99 * min(step_len(x, dx), step_len(s, ds), step_len(w, dw))
        ad = 0.99 * min(step_len(y, dy), step_len(z, dz), step_len(v, dv))
        ap, ad = min(ap, 1.0), min(ad, 1.0)
        x += ap * dx; s += ap * ds; w += ap * dw
        y += ad * dy; z += ad * dz; v += ad * dv
    if best[0] > 1e-5:
        raise RuntimeError("IPM did not converge (merit %.2e)" % best[0])
    return best[1]
