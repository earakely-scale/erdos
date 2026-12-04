# exact Python model of the Lean test rowCheck (ErdosSwarm/Erdos530Gap428/RowCheck.lean)
import numpy as np
from sim import P, Q, Cn, num
n = 3782
def wHat(m):
    return (134*max(1344-m,0)+1346*max(672-m,0)+6472*max(336-m,0)+20048*max(168-m,0)+58880*max(84-m,0)
            +179040*max(42-m,0)+104160*max(14-m,0)+1121433600*max(1-m,0))
WH = np.array([wHat(abs(m)) for m in range(-1343, 1344)], dtype=object)
WHs = np.array([wHat(abs(m)) if m != 0 else wHat(0) - 1121433600 for m in range(-1343, 1344)], dtype=np.float64)   # without the spike
TC = 21710650484793801084291; COEFF = 37768868659200
_numcache = {}
def nums(i):
    if i not in _numcache:
        _numcache[i] = [num(i, j) for j in range(n)]
    return _numcache[i]
def level(i, a):
    """a: list of ints (0 <= a < 2^24). Returns (c, slack) with slack = COEFF*c - E - TC (must be >= 0), exact."""
    a = [int(x) for x in a]
    assert min(a) >= 0 and max(a) < 2**24
    af = np.array(a, dtype=np.int64)
    # exact potential: split kernel into low/high parts to stay inside int64
    wlo = np.array([int(w) & 0xFFFF for w in WH], dtype=np.int64); whi = np.array([int(w) >> 16 for w in WH], dtype=np.int64)
    plo = np.convolve(af, wlo)[1343:1343+n]; phi = np.convolve(af, whi)[1343:1343+n]
    pot = [int(l) + (int(h) << 16) for l, h in zip(plo, phi)]
    nm = nums(i)
    v = min(134400*nm[j] + 5432*pot[j] for j in range(n))
    c = (v//134400 - 5431)//5432
    E = sum(a[j]*pot[j] for j in range(n))
    return c, COEFF*c - E - TC
if __name__ == "__main__":
    import sys
    A = np.load("A_all.npy")
    res = []
    for i in range(0, 1891, int(sys.argv[1]) if len(sys.argv) > 1 else 63):
        c, sl = level(i, A[:, i])
        res.append((i, sl / (134400*2**40)))
        print(i, c, f"margin {sl/(134400*2**40):.3f}", flush=True)
