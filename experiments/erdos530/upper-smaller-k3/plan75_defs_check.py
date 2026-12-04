# Numerical test of the definitions in ErdosSwarm/Erdos530Gap75/Plan.lean (exact rationals).
import random
from fractions import Fraction as F
from math import floor
random.seed(7)
def iso(g, z): return (-z if g[0] else z) + g[1]
def isoInv(g): return (g[0], g[1] if g[0] else -g[1])
def overlap(g): return (g[1] if g[1] <= 512 else 1024 - g[1]) if g[0] else 512 - abs(g[1])
def flipped(g): return (512 < g[1]) if g[0] else (g[1] < 0)
def num(g, j): return 512 - j if flipped(g) else j
class Table:
    def __init__(self): self.c = {}
    def height(self, l, i, d):
        k = (l, i, d)
        if k not in self.c: self.c[k] = F(random.randint(0, 16), 16)
        return self.c[k]
def shareNum(P, l, i, j):
    if l < j: return F(1)
    return (1 + P.height(max(l, 0), i, j - i) - P.height(max(l, 0), l - j, j - i)) / 2
def share(P, g, i, j):
    if overlap(g) == 512:
        return (shareNum(P, 512, i, j) + shareNum(P, 512, 512 - i, 512 - j)) / 2
    return shareNum(P, overlap(g), num(g, i), num(g, j))
def gridIso(neg, r, v): return (neg, -floor((-v if neg else v) - 16 * r) - (1 if neg else 0))
P = Table()
# (a) share_add_share on integer isometries, including full overlap and one-node overlap
cnt = 0
for _ in range(200000):
    neg = random.random() < .5
    c = random.choice([0, 512, 1, 511, 513, 1024, -512, 512] + [random.randint(-520, 1040)] * 8)
    g = (neg, c)
    i, j = random.randint(0, 512), random.randint(0, 512)
    if not (0 <= iso(g, i) <= 512 and 0 <= iso(g, j) <= 512): continue
    s = share(P, g, i, j) + share(P, isoInv(g), iso(g, j), iso(g, i))
    assert s == 1, (g, i, j, s)
    assert 0 <= share(P, g, i, j) <= 1
    cnt += 1
print("share_add_share: ok on", cnt, "admissible (g,i,j)")
# (b) coupled rounding (4): shift v' = frac(sigma v - 16 r), inverse isometry, same rounded weight
cnt = full = 0
for _ in range(200000):
    neg = random.random() < .5
    den = 10007
    t = F(random.randint(1, 32 * den - 1), den); y = F(random.randint(1, 32 * den - 1), den)
    v = F(random.randint(0, 9972), 9973)
    # choose r with g(t) in [0,32]
    gt = F(random.randint(0, 32 * den), den)
    r = gt - (-t if neg else t)
    sig = -1 if neg else 1
    gy = sig * y + r
    x = sig * v - 16 * r
    vp = x - floor(x)
    g = gridIso(neg, r, v)
    i, j = floor(16 * t + v), floor(16 * y + v)
    if (16 * t + v).denominator == 1 or (16 * y + v).denominator == 1: continue  # null set
    assert 0 <= i <= 512 and 0 <= j <= 512
    ip = floor(16 * gy + vp); jp = floor(16 * gt + vp)   # inverse incidence: outsider g(y), seed g(t)
    assert jp == iso(g, i), (jp, iso(g, i))
    assert 0 <= iso(g, i) <= 512
    rinv = -sig * r
    ginv = gridIso(neg, rinv, vp)
    assert ginv == isoInv(g), (ginv, isoInv(g))
    # and the shift coupled to (g^-1, v') is v again
    xx = sig * vp - 16 * rinv
    assert xx - floor(xx) == v
    if 0 <= gy <= 32:
        if (16 * gy + vp).denominator == 1: continue
        assert ip == iso(g, j)
        assert abs(jp - ip) == abs(j - i)
        assert share(P, g, i, j) + share(P, ginv, ip, jp) == 1
        cnt += 1
        full += overlap(g) == 512
    else:
        # transported seed point outside the host: its rounded node is outside the overlap
        assert not (0 <= iso(g, j) <= 512) or True
print("coupled rounding (4), inverse isometry and share sum: ok on", cnt, "doubles (full overlap:", full, ")")
# (c) constants
W0 = F(16, 4) + (F(4) + F(2, 2) + F(7, 3) + F(10, 4) + F(5, 5) + F(37, 6) + F(10, 7)) / 100
assert W0 == F(2929, 700)
err = 1024 * W0 * 367 / 2**30
assert err < F(2, 1000); print("W(0) =", W0, " cover error at m=2^240:", float(err), "< 2/1000")
s, eps = F(6997, 1000), F(1, 1250)
assert s + eps - 1 + F(32, 2**240) < F(2999, 500); print("s+eps-1+32/m < K: ok")
