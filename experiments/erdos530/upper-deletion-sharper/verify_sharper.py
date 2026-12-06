"""Independent verification for experiments/erdos530/upper-deletion-sharper/NOTES.md (t-a54ce1cfaa).

Written without importing or copying check.py / check_examples.py.  Python 3.10+, NumPy.
Run from the repository root:  python3 -B experiments/erdos530/upper-deletion-sharper/verify_sharper.py
Sections: [K] kernel identities, [G] exact grid certificate for Lemma 4 (all lengths, via the cut lemma),
[X] cut-insertion replay, [F] finite constants of §5, [L] limiting coefficients, [C] §2 crossover brackets.
"""
import math, numpy as np, sys, time
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
from multiprocessing import Pool

SPAN = 72                 # broad tent half-width in mesh units (6 * 12)
DIAG = 1728               # 576 * 3, the narrow tent at 0
Q = 12 * 2**18            # charge unit: c_j = C_j / Q, so 1/12 = 2**18
KAPPA = Q // 12
A = 720                   # arm clip
MINN = 150

def tri_float(c):
    # sum_k (72-|j-k|)_+ c_k  =  box72 * box72, rows of a 2D array
    p = np.pad(c, ((0, 0), (SPAN - 1, SPAN - 1)))
    s = np.cumsum(np.pad(p, ((0, 0), (1, 0))), axis=1); b1 = s[:, SPAN:] - s[:, :-SPAN]
    s = np.cumsum(np.pad(b1, ((0, 0), (1, 0))), axis=1); return s[:, SPAN:] - s[:, :-SPAN]

def tri_int(C):
    p = np.pad(C, ((0, 0), (SPAN - 1, SPAN - 1)))
    s = np.zeros((p.shape[0], p.shape[1] + 1), np.int64); np.cumsum(p, axis=1, out=s[:, 1:])
    b1 = s[:, SPAN:] - s[:, :-SPAN]
    s = np.zeros((b1.shape[0], b1.shape[1] + 1), np.int64); np.cumsum(b1, axis=1, out=s[:, 1:])
    return s[:, SPAN:] - s[:, :-SPAN]

def local_num(n, blocks):
    """576 * lower bound of w_{j-i} over the block, i.e. g at the farther endpoint (spike only for singletons)."""
    j = np.arange(n + 1)[None, :]
    lo = np.array([b[0] for b in blocks])[:, None]; hi = np.array([b[1] for b in blocks])[:, None]
    dist = np.maximum(np.abs(j - lo), np.abs(j - hi))
    return np.maximum(SPAN - dist, 0) + DIAG * (dist == 0)

def plateau_mask(n, cuts):
    f = np.zeros(n + 1, bool)
    for m in cuts: f[m - 70 : m + 72] = True
    return f

def runs(mask):
    idx = np.nonzero(mask)[0]; out = []; st = idx[0]
    for a, b in zip(idx[:-1], idx[1:]):
        if b != a + 1: out.append((st, a)); st = b
    out.append((st, idx[-1])); return out

def solve_float(n, loc, fixed, iters=150):
    b = 1.0 - 25.0 * loc / 2304.0             # 1 - (25/4) * loc/576
    c = np.full(loc.shape, 1 / 12.0)
    for _ in range(iters):
        g = (DIAG * c + tri_float(c)) / 576.0
        c = np.maximum(0.0, c - (g - b) / 12.0)
        if fixed is not None: c[:, fixed] = 1 / 12.0
    if fixed is not None: c[:, fixed] = 1 / 12.0
    return c

def exact_check(n, C, loc):
    gC = DIAG * C + tri_int(C)
    ok_pot = (4 * gC + 25 * Q * loc >= 2304 * Q)
    return gC, ok_pot

def certify_rows(n, loc, fixed):
    c = solve_float(n, loc, fixed)
    C = np.ceil(c * Q * (1 + 2e-6)).astype(np.int64) + 1
    if fixed is not None: C[:, fixed] = KAPPA
    free = np.ones(n + 1, bool) if fixed is None else ~fixed
    for _ in range(200):                     # coordinatewise upward repair at free nodes
        gC, ok = exact_check(n, C, loc)
        if ok.all(): break
        deficit = np.maximum(0, 2304 * Q - 25 * Q * loc - 4 * gC)   # in units of 4*gC
        need = (deficit + 4 * 1800 - 1) // (4 * 1800)
        bump = need.copy()
        if fixed is not None:
            # a deficit at a plateau node is paid by the free node just outside the nearer plateau edge
            for (p0, p1) in runs(fixed):
                for r in range(C.shape[0]):
                    for j in np.nonzero(need[r, p0:p1 + 1])[0] + p0:
                        k = p0 - 1 if j - p0 <= p1 - j else p1 + 1
                        g = SPAN - abs(j - k)
                        bump[r, k] = max(bump[r, k], -(-int(deficit[r, j]) // (4 * g)))
            bump[:, fixed] = 0
        C = C + bump
    gC, ok = exact_check(n, C, loc)
    res = []
    for r in range(C.shape[0]):
        E = int(np.dot(C[r].astype(object), gC[r].astype(object)))
        okE = 300 * E <= 576 * Q * Q * (25 * n - 606)
        marg = (576 * Q * Q * (25 * n - 606) - 300 * E) / (300 * 576 * Q * Q)
        if fixed is not None:
            assert (C[r, fixed] == KAPPA).all()
        res.append((bool(ok[r].all()) and okE, marg))
    return res

def blocks_for(n, lo, hi):
    """Cover centres lo..hi at length n (no cuts), bisecting failed blocks. Returns (#cases, #blocks, min margin, fails)."""
    todo = []; w = 1
    # initial partition: singletons near the end, growing blocks inward
    i = lo
    while i <= hi:
        width = 1 if i < 8 else min(64, max(1, (i - 4) // 2))
        todo.append((i, min(hi, i + width - 1))); i += width
    nb = 0; minm = 1e9; fails = []
    while todo:
        res = certify_rows(n, local_num(n, todo), None)
        nxt = []
        for blk, (ok, m) in zip(todo, res):
            if ok: nb += 1; minm = min(minm, m)
            elif blk[0] == blk[1]: fails.append((n, blk[0], m))
            else:
                mid = (blk[0] + blk[1]) // 2; nxt += [(blk[0], mid), (mid + 1, blk[1])]
        todo = nxt
    return hi - lo + 1, nb, minm, fails

def do_length(n):
    lo = max(0, n - A); hi = n // 2
    if n >= A: lo = n - A + 1                 # i = n - 720 is the cut case
    if lo > hi: return n, 0, 0, 1e9, []
    return (n,) + blocks_for(n, lo, hi)

def do_cut(a):
    """Case (a, 720): cut at the midpoint of the right arm; (720, 720) also cuts the left arm."""
    n = a + A; i = a
    cuts = [i + A // 2]
    if a == A: cuts.append(A // 2)
    fixed = plateau_mask(n, cuts)
    (ok, m), = certify_rows(n, local_num(n, [(i, i)]), fixed)
    return a, ok, m

# ---------------------------------------------------------------- [K] kernel
def T(h, z):
    z = abs(z); return max(Fr(0), 1 - z / h) / h

def W(z):
    return T(Fr(1, 12), z) / 4 + 3 * T(Fr(6), z) / 4

def check_kernel():
    for d in range(-80, 81):
        g = max(SPAN - abs(d), 0) + DIAG * (d == 0)
        assert W(Fr(d, 12)) == Fr(g, 576), d
    # W is linear between consecutive points of the 1/12 mesh (knots at 0, ±1/12, ±6 only)
    for d in range(-80, 80):
        mid = W(Fr(2 * d + 1, 24)); assert mid == (W(Fr(d, 12)) + W(Fr(d + 1, 12))) / 2
    assert sum(W(Fr(d, 12)) for d in range(-72, 73)) == 12          # potential of the constant 1/12
    assert W(0) == Fr(25, 8)
    # 576 G = 1728 I + B B^T with B the incidence matrix of length-72 integer windows (so G is PSD)
    n = 200
    B = np.zeros((n + 1, n + 72), np.int64)
    for t in range(-71, n + 1):
        for j in range(max(0, t), min(n, t + 71) + 1): B[j, t + 71] = 1
    g = np.array([[max(SPAN - abs(j - k), 0) + DIAG * (j == k) for k in range(n + 1)] for j in range(n + 1)])
    assert (g == DIAG * np.eye(n + 1, dtype=np.int64) + B @ B.T).all()
    # the integer convolution used below agrees with the direct sum
    rng = np.random.default_rng(1)
    for n in (150, 151, 333):
        C = rng.integers(0, 10**6, size=(3, n + 1))
        direct = np.array([[sum((max(SPAN - abs(j - k), 0)) * int(C[r, k]) for k in range(n + 1)) for j in range(n + 1)] for r in range(3)])
        assert (tri_int(C) == direct).all()
    print("[K] kernel w_d = W(d/12) = ((72-|d|)_+ + 1728[d=0])/576, sum 12, W(0)=25/8, PSD window identity, convolution: ok")

# ---------------------------------------------------------------- [X] cut insertion replay
def certify_vector(n, i, C):
    loc = local_num(n, [(i, i)])
    gC, ok = exact_check(n, C[None, :], loc)
    E = int(np.dot(C.astype(object), gC[0].astype(object)))
    return bool(ok.all()) and 300 * E <= 576 * Q * Q * (25 * n - 606)

def replay_cuts():
    """Stretch a few certified cut cases by inserting r nodes of charge 1/12 and recheck from scratch."""
    import itertools
    count = 0
    for a in (0, 1, 2, 5, 37, 300, 719, 720):
        n = a + A; i = a; cuts = [i + A // 2] + ([A // 2] if a == A else [])
        fixed = plateau_mask(n, cuts)
        C = build_cut_charges(n, i, fixed)
        assert certify_vector(n, i, C)
        for m in cuts:
            assert (C[m - 70 : m + 72] == KAPPA).all()          # plateau [m-70, m+71] at the cut m|m+1
        for r in (1, 5, 72, 143, 1000):
            C2 = C.copy(); i2 = i
            for m in sorted(cuts, reverse=True):              # insert after node m (right cut first keeps indices)
                C2 = np.concatenate([C2[: m + 1], np.full(r, KAPPA, np.int64), C2[m + 1 :]])
                if m < i2: i2 += r
            assert certify_vector(len(C2) - 1, i2, C2), (a, r)
            count += 1
    print(f"[X] cut lemma replay: {count} stretched vectors (r up to 1000 per cut) recertified exactly: ok")

def build_cut_charges(n, i, fixed):
    loc = local_num(n, [(i, i)])
    c = solve_float(n, loc, fixed)
    C = np.ceil(c * Q * (1 + 2e-6)).astype(np.int64) + 1
    C[:, fixed] = KAPPA
    for _ in range(200):
        gC, ok = exact_check(n, C, loc)
        if ok.all(): break
        deficit = np.maximum(0, 2304 * Q - 25 * Q * loc - 4 * gC)
        bump = (deficit + 4 * 1800 - 1) // (4 * 1800)
        for (p0, p1) in runs(fixed):
            for j in np.nonzero(bump[0, p0:p1 + 1])[0] + p0:
                k = p0 - 1 if j - p0 <= p1 - j else p1 + 1
                bump[0, k] = max(bump[0, k], -(-int(deficit[0, j]) // (4 * (SPAN - abs(j - k)))))
        bump[:, fixed] = 0
        C = C + bump
    return C[0]

# ---------------------------------------------------------------- [F] finite constants of §5
def check_finite():
    Aa = 401; s = Fr(25, 2); sig = Fr(2, 25); kap = Fr(23, 25); q = Fr(23, 24) ** 2; d = 1 - q
    lam0 = Fr(1, 1000); f = Fr(32 * Aa, 2 ** 46); W0 = Fr(25, 8)
    m0 = 2 ** 512; L0 = 2 ** 46; H0 = 2 ** 434
    J0 = 64 * 2 ** 256 * 2 ** 69                         # 64 sqrt(m0) L0^(3/2)
    P0 = 2 ** 16 * 2 ** 768 * 2 ** 23                    # 2^16 m0^(3/2) L0^(1/2)
    Q4 = Aa * m0 * L0 ** 3; V = 4 * Aa * m0 * L0 ** 3
    assert J0 == 2 ** 331 and q > Fr(1, 2) and s * d > 1 and kap / Fr(23, 24) == Fr(24, 25)
    assert 3 <= L0 and L0 ** 2 <= m0 and Fr(32 * Aa, L0) <= f
    assert 2 * 14 * m0 * J0 <= H0 ** 2                    # packing side condition 2|B|J <= H^2
    # R = ceil(12/lam)/12 for lam in [lam0, sig]
    ceil = lambda x: -((-x.numerator) // x.denominator)
    assert Fr(ceil(12 / sig), 12) == Fr(25, 2) and Fr(ceil(12 / lam0), 12) == 1000   # R range for lam in [lam0, sig]
    # x <= 1 + 1e-6 from (5) with D = M/1e7 and (3)
    xsq = (1 + Fr(1, 10 ** 7)) * (1 + Fr(10 ** 7) * (Aa * m0 + 2 * V) / Fr(m0) ** 2)
    assert xsq <= (1 + Fr(1, 10 ** 6)) ** 2
    # (12) at m0 with R = 1000, |B| <= 14m/R, |S| <= 2m
    R = 1000
    err = W0 * (3136 * Fr(m0 * J0, H0 ** 2) + Fr(14 * R * L0 * (1 + 300 * J0 + 8 * H0), m0)
                + Fr(R * R, m0 * m0) * (48 * P0 + 100 * Q4 + 2 * V + Aa * m0))
    assert err < Fr(4, 10000)
    # powers of y = m/m0 (L ~ y^(1/16), J ~ y^(1/2+3/32), H ~ y^(7/8), P ~ y^(3/2+1/32))
    eL, eJ, eH, eP, eQ = Fr(1, 16), Fr(1, 2) + Fr(3, 32), Fr(7, 8), Fr(3, 2) + Fr(1, 32), 1 + 3 * Fr(1, 16)
    pw = [1 + eJ - 2 * eH, eL - 1, eL + eJ - 1, eL + eH - 1, eP - 2, eQ - 2, Fr(-1)]
    assert pw == [Fr(-5, 32), Fr(-15, 16), Fr(-11, 32), Fr(-1, 16), Fr(-15, 32), Fr(-13, 16), -1]
    assert 1 + eJ <= 2 * eH                              # packing condition persists
    lhs_gain = Fr(1, 50) - 2 * (sig / 12 + 1000 * f)
    assert lhs_gain > err and lhs_gain > Fr(4, 10000)
    # u < 2 in all branches
    assert 1 + (s - 1) * sig < 2 and 2 - sig < 2 and 1 + Fr(1, 10 ** 6) + s * lam0 < 2
    mean = f + q * max(1 + (s * d - 1) * sig, 1 + Fr(1, 10 ** 6) + s * d * lam0)
    assert mean < kap - Fr(13, 100000)
    z = Fr(1, 10 ** 4); assert z <= 4 * d and mean + z < kap
    # e^0.7 > 2 (Taylor lower bound), so log 2 < 0.7
    assert sum(Fr(7, 10) ** k / Fr(math.factorial(k)) for k in range(6)) > 2
    # outer count: p0^3 = 3240000 log M / (sig m0) with log M <= 1024*0.7
    p0cube = Fr(3240000) * Fr(1024 * 7, 10) / (sig * m0)
    assert p0cube < Fr(1, 2 ** 474)
    tot = (2 * Fr(1, 2 ** 158) + Fr(1, m0)) * Fr(1024 * 7, 10) + f * (1 + 41 * Fr(7, 10)) + Fr(3 * 512 * 7, 10) / m0
    assert tot < Fr(6, 10 ** 9) < z * z / (8 * d)
    print("[F] §5 at m0=2^512: (12) error %.3e < 4e-4 < Lemma-4 gain %.6f; mean %.10f < kappa-0.00013 by %.2e;"
          " count %.3e < 6e-9 < z^2/(8 delta) = %.3e: ok" % (err, lhs_gain, mean, kap - Fr(13, 100000) - mean, tot, z * z / (8 * d)))

# ---------------------------------------------------------------- [L] limits
def check_limits():
    assert Fr(23, 25) < Fr(95916631, 10 ** 8) ** 2 and Fr(31, 32) < Fr(98425099, 10 ** 8) ** 2
    s = Fr(25, 2)
    for sig, kap in ((Fr(2, 25), Fr(23, 25)), (Fr(1, 32), Fr(31, 32))):
        for dd in (Fr(1, 10), Fr(1, 1000), Fr(1, 10 ** 9)):
            q = kap - dd
            if q <= Fr(1, 2): continue
            B = q * (1 + sig * max(Fr(0), s * (1 - q) - 1))
            assert B < kap
            if sig == 1 / s: assert B == kap - (1 - q) * dd
    print("[L] B_{sigma,s}(q) < kappa for q < kappa (sigma = 2/25, 1/32; s = 25/2); sqrt(23/25) < 0.95916631,"
          " sqrt(31/32) < 0.98425099: ok")

# ---------------------------------------------------------------- [C] §2 crossover brackets
def check_crossover():
    getcontext().prec = 60
    r2 = Decimal(2).sqrt()
    a_lo = Fr(r2 - Decimal(10) ** -50) - 1; a_hi = Fr(r2 + Decimal(10) ** -50) - 1
    assert (a_lo + 1) ** 2 < 2 < (a_hi + 1) ** 2
    kap = Fr(31, 32); b = Fr(5997, 32000)
    def f(qq, th, a):
        return (1 + b) * qq - Fr(96, 95) * b * qq ** 2 - th * b * (96 * a - 1) ** 2 / (95 * 96 * 144) * qq ** 2 * (1 - qq) ** 4 - kap
    for th, clo, chi in ((0, Fr(986623438006, 10 ** 12), Fr(986623438009, 10 ** 12)),
                         (1, Fr(986623437800, 10 ** 12), Fr(986623437803, 10 ** 12))):
        qlo, qhi = (kap / chi) ** 2, (kap / clo) ** 2         # coefficient kap/sqrt(q) in (clo, chi) iff q in (qlo, qhi)
        assert Fr(964, 1000) < qlo < qhi < Fr(965, 1000)
        assert f(qlo, th, a_lo) < 0 < f(qhi, th, a_hi)          # f decreases in a
        # f increasing on [0.964, 0.965]: derivative >= (1+b) - (192/95) b q - th*bound
        dmin = (1 + b) - Fr(192, 95) * b * Fr(965, 1000) - th * b * (96 * a_hi - 1) ** 2 / (95 * 96 * 144) * 6   # |d/dq q^2(1-q)^4| <= 6 on [0,1]
        assert dmin > 0
    print("[C] §2 crossover: unique root in (0.964, 0.965); coefficient brackets at theta = 0, 1 confirmed: ok")

# ---------------------------------------------------------------- main
def check_grid():
    t0 = time.time()
    with Pool(4) as pool:
        Ls = pool.map(do_length, range(MINN, 2 * A + 1), chunksize=8)
        Cs = pool.map(do_cut, range(0, A + 1), chunksize=8)
    cases = sum(x[1] for x in Ls); blocks = sum(x[2] for x in Ls)
    fails = [f for x in Ls for f in x[4]] + [x for x in Cs if not x[1]]
    assert not fails, fails[:5]
    print(f"[G] Lemma 4 grid certificate: {cases} uncut (length, centre) cases in {blocks} blocks, lengths {MINN}..{2*A},"
          f" min margin {min(x[3] for x in Ls):.6f}; {len(Cs)} cut cases (a, 720), min margin {min(x[2] for x in Cs):.6f};"
          f" total {cases + len(Cs)} reflected cases; {time.time() - t0:.0f} s: ok")

if __name__ == "__main__":
    check_kernel(); check_grid(); replay_cuts(); check_finite(); check_limits(); check_crossover()
    print("all checks passed")
