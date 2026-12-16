"""The #530 chain's container stages on a Sidon target, for the terminal-graph census (t-a556ec22f7).

first_reduction: upper-slope §1 "First reduction".  T = h points of the target I, h = ceil(m^(7/8)).  On [M] \\ T two
points are adjacent when their positive difference is a difference of T.  While at least 4M/h vertices remain, query a
vertex of maximum degree (smallest such): "yes" (in I) records it and removes it and its neighbours, "no" removes it.
The first container is T ∪ recorded ∪ remainder; it contains I (asserted).
The refinement is fastrefine.refine, an incremental copy of refine_sim.refine (upper-marginal-sharp/terminal), the
paper's lexicographic five-rule refinement with ordinary thresholds L, L, L^2, L^2, L^3 (validate.py checks equality)."""
import math, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'upper-marginal-sharp', 'terminal'))
sys.path.insert(0, HERE)
from fastrefine import refine  # noqa: E402


def first_reduction(M, I, h, rng):
    I = set(I)
    T = sorted(rng.sample(sorted(I), h))
    D = sorted({b - a for a in T for b in T if b > a})
    assert len(D) == h * (h - 1) // 2          # T Sidon: distinct differences
    Ts = set(T)
    inU = [False] * (M + 2)
    for x in range(1, M + 1):
        if x not in Ts:
            inU[x] = True
    deg = [0] * (M + 2)
    for x in range(1, M + 1):
        if inU[x]:
            deg[x] = sum(1 for d in D if (x + d <= M and inU[x + d])) + sum(1 for d in D if (x - d >= 1 and inU[x - d]))
    u = M - h
    rec = []

    def remove(x):
        nonlocal u
        inU[x] = False
        u -= 1
        deg[x] = -1
        for d in D:
            for y in (x + d, x - d):
                if 1 <= y <= M and inU[y]:
                    deg[y] -= 1

    while u >= 4 * M / h:
        v = max(range(1, M + 1), key=lambda x: (deg[x], -x))
        assert inU[v]
        if v in I:
            nb = [y for d in D for y in (v + d, v - d) if 1 <= y <= M and inU[y]]
            rec.append(v)
            remove(v)
            for y in nb:
                if inU[y]:
                    remove(y)
        else:
            remove(v)
    rem = [x for x in range(1, M + 1) if inU[x]]
    C = sorted(Ts | set(rec) | set(rem))
    assert I <= set(C)
    return C, T, rec


def stages(M, I, seed=530, L1=None):
    """first container, then the second reduction at L1 (default ceil(m^(1/4))); returns the outer container F1 ∪ U1"""
    m = math.sqrt(M)
    h = math.ceil(m ** 0.875)
    rng = random.Random(seed)
    C1, T, rec = first_reduction(M, I, h, rng)
    L1 = L1 or math.ceil(m ** 0.25)
    U1, adj1, F1, E1, origin1, steps1, nq1 = refine(C1, I, L1)
    C2 = sorted(set(F1) | set(U1))
    return dict(h=h, C1=C1, T=T, rec=rec, L1=L1, F1=F1, U1=sorted(U1), E1=E1, C2=C2, steps1=steps1, nq1=nq1)


if __name__ == "__main__":
    import time
    from sidon import targets
    M = int(sys.argv[1])
    for name, I in targets(M):
        t0 = time.time()
        s = stages(M, I)
        print(M, name, '|I|', len(I), 'h', s['h'], '|C1|', len(s['C1']), 'rec', len(s['rec']), 'L1', s['L1'],
              '|F1|', len(s['F1']), '|U1|', len(s['U1']), '|E1|', len(s['E1']), 'quads1', s['nq1'],
              '|C2|', len(s['C2']), f"{time.time() - t0:.1f}s", flush=True)
