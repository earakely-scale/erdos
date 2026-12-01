"""Hou-Zhao multi-kernel certificates: for fixed kernels solve the boundary QP exactly
(active-set on the dual), giving a, b and sqrt(ab).

Certificate: kernels p^(r) (length m, p>=0, sum 1), weights lam_r (>=0, sum 1),
boundary vectors w^(r)_j for j < L*m (w_j = 1 for j >= L*m).
Covering: sum_r lam_r sum_i p^(r)_i w^(r)_{q+i} >= 1, 0 <= q <= L*m.
a = m * sum_r lam_r sum_i p_i^2,  b = 1 + 2*((1/m) sum_r lam_r sum_{j<Lm} w_j^2 - L).
"""
import numpy as np
from scipy.optimize import minimize
from fractions import Fraction as F


def blocks(p, L):
    m = len(p); B = L * m
    M = np.zeros((B + 1, B))
    t = np.zeros(B + 1)            # contribution of the w=1 tail
    for q in range(B + 1):
        for i in range(m):
            j = q + i
            if j < B: M[q, j] += p[i]
            else: t[q] += p[i]
    return M, t


def nnls(A, b, maxiter=None, tol=None):
    """Lawson-Hanson NNLS (own implementation: scipy 1.11's nnls returns wrong answers here)."""
    m, n = A.shape
    maxiter = maxiter or 3 * n
    tol = tol or 10 * max(m, n) * np.finfo(float).eps * np.linalg.norm(A, 1)
    x = np.zeros(n); P = np.zeros(n, bool)
    wv = A.T @ (b - A @ x)
    it = 0
    while (~P).any() and wv[~P].max() > tol and it < maxiter:
        j = np.argmax(np.where(~P, wv, -np.inf)); P[j] = True
        while True:
            it += 1
            z = np.zeros(n)
            z[P] = np.linalg.lstsq(A[:, P], b, rcond=None)[0]
            if z[P].min() > 0: break
            mask = P & (z <= 0)
            alpha = np.min(x[mask] / (x[mask] - z[mask]))
            x = x + alpha * (z - x)
            P &= x > tol
            x[~P] = 0
        x = z
        wv = A.T @ (b - A @ x)
    return x, np.linalg.norm(A @ x - b)


def solve_qp(ps, lams, L):
    """min sum lam_r |w_r|^2  s.t.  sum lam_r (M_r w_r + t_r) >= 1, by Lawson-Hanson LDP
    (least-distance programming reduced to NNLS).  Returns (value, ws, u, min covering)."""
    B = L * len(ps[0])
    c = np.ones(B + 1); cols = []; Ms = []; ts = []
    for p, lam in zip(ps, lams):
        M, t = blocks(p, L)
        Ms.append(M); ts.append(t)
        c = c - lam * t
        cols.append(np.sqrt(lam) * M)          # x_r = sqrt(lam_r) w_r
    G = np.hstack(cols)                         # (B+1) x (K*B)
    n = G.shape[1]
    E = np.vstack([G.T, c[None, :]])
    f = np.zeros(n + 1); f[-1] = 1.0
    u, _ = nnls(E, f, maxiter=50 * (B + 1))
    r = E @ u - f
    x = -r[:n] / r[n]
    ws = [x[k * B:(k + 1) * B] / np.sqrt(lam) for k, lam in enumerate(lams)]
    val = float(x @ x)
    cover = sum(l * (M @ w + t) for l, M, w, t in zip(lams, Ms, ws, ts))
    return val, ws, u, cover.min()


def ab(ps, lams, L):
    m = len(ps[0])
    val, ws, y, mincov = solve_qp(ps, lams, L)
    a = m * sum(l * np.sum(np.asarray(p) ** 2) for l, p in zip(lams, ps))
    b = 1 + 2 * (val / m - L)
    return a, b, ws, mincov


def exact_check(ps, lams, ws, L, denom=10**9):
    """Rationalize (p, lam, w), rescale w up so the covering holds exactly, return exact a*b."""
    m = len(ps[0]); B = L * m
    P = [[F(round(x * denom), denom) for x in p] for p in ps]
    P = [[x / sum(p) for x in p] for p in P]
    Lm = [F(round(x * denom), denom) for x in lams]; Lm = [x / sum(Lm) for x in Lm]
    W = [[F(round(x * denom), denom) for x in w] for w in ws]
    def cov(W):
        out = []
        for q in range(B + 1):
            s = F(0)
            for r in range(len(P)):
                for i in range(m):
                    j = q + i
                    s += Lm[r] * P[r][i] * (W[r][j] if j < B else 1)
            out.append(s)
        return out
    cv = cov(W)
    # if some covering < 1, add a uniform delta to all boundary w (covering is monotone in w)
    worst = min(cv)
    if worst < 1:
        d = (1 - worst) * 2   # adding d to every w_j raises each covering sum by at most d, at least d*(mass on boundary)
        # safe: increase until all >=1
        while min(cv) < 1:
            W = [[x + d for x in w] for w in W]; cv = cov(W); d *= 2
    A = m * sum(l * sum(x * x for x in p) for l, p in zip(Lm, P))
    Bv = 1 + 2 * (sum(l * sum(x * x for x in w) for l, w in zip(Lm, W)) / m - L)
    assert min(cv) >= 1 and all(x >= 0 for p in P for x in p)
    return A * Bv, min(cv)


if __name__ == '__main__':
    p = [F(8, 45), F(29, 45), F(8, 45)]
    w = [F(3, 10), F(121, 100), F(47, 50), F(51, 50), 1, 1]
    a = 3 * sum(x * x for x in p); b = 1 + 2 * (sum(x * x for x in w) / 3 - 2)
    print('track C cert exact ab =', a * b, float(a * b) ** .5)
    A, Bv, ws, mc = ab([np.array([8, 29, 8]) / 45], [1.0], 2)
    print('QP-optimal w for that kernel: sqrt(ab)=', (A * Bv) ** .5, 'mincov', mc, ws[0].round(4))


_WARM = {}


def solve_qp_fast(ps, lams, L):
    """Same QP as solve_qp, via its dual  min_{y>=0} 1/4 y'Hy - c'y  (H = sum lam M M', the
    trivial last row q = Lm dropped so H is positive definite), solved by a primal-dual
    active-set (semismooth Newton) iteration warm-started from the previous active set.
    Falls back to solve_qp if it does not settle.  Returns the same tuple, with u := mu
    (the covering multipliers, length Lm+1)."""
    B = L * len(ps[0])
    c = np.ones(B + 1); Ms = []; ts = []; H = np.zeros((B, B))
    for p, lam in zip(ps, lams):
        M, t = blocks(p, L)
        Ms.append(M); ts.append(t); c = c - lam * t
        H += lam * M[:B] @ M[:B].T
    cc = c[:B]
    key = (len(ps), len(ps[0]), L)
    S = _WARM.get(key, np.ones(B, bool))
    for it in range(100):
        y = np.zeros(B)
        if S.any():
            try:
                y[S] = np.linalg.solve(H[np.ix_(S, S)], 2 * cc[S])
            except np.linalg.LinAlgError:
                y[S] = np.linalg.lstsq(H[np.ix_(S, S)], 2 * cc[S], rcond=None)[0]
        g = 0.5 * H @ y - cc
        Snew = (y - g) > 0
        if (Snew == S).all():
            break
        S = Snew
    else:
        val, ws, u, mc = solve_qp(ps, lams, L)
        cv = np.ones(B + 1); cv = cv - sum(l * t for l, t in zip(lams, ts))
        return val, ws, 2 * u / (1 - cv @ u), mc
    if y.min() < -1e-9 or g.min() < -1e-9:
        val, ws, u, mc = solve_qp(ps, lams, L)
        cv = np.ones(B + 1); cv = cv - sum(l * t for l, t in zip(lams, ts))
        return val, ws, 2 * u / (1 - cv @ u), mc
    _WARM[key] = S
    mu = np.concatenate([np.maximum(y, 0), [0.0]])
    ws = [M.T @ mu / 2 for M in Ms]
    val = sum(l * w @ w for l, w in zip(lams, ws))
    cover = sum(l * (M @ w + t) for l, M, w, t in zip(lams, Ms, ws, ts))
    return val, ws, mu, cover.min()
