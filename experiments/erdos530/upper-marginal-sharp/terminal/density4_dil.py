# DENSITY4-negative item 5 [computation]: cross length coincidences between two dilated
# copies of one DENSITY2-like pool block, sampled over random scaling pairs.
#
# Block B0 = {63*c + D_x : c in positions, x in 0..5}, positions c_i = Y*i + (i^2 mod p),
# Y = ceil(2p/g), D = (0,1,3,7,15,31) (as in DENSITY2, without records/dummies).
# H(l) = number of pairs of B0 with difference l (all pairs, an upper proxy for nonedge pairs).
# For scalings s_i != s_j, the number of ordered length coincidences s_i*l = s_j*l' is
#     C(s_i, s_j) = sum_{u>=1} H(a u) H(b u),   a = s_j/gcd, b = s_i/gcd,
# i.e. the alive cross four-sets the two blocks would create (DENSITY3 Lemma 1).
# Prediction (DENSITY4-negative.md item 1), hbar = P/W0, theta = density of the family in [S,2S):
#     all     : 2(1-ln2) * (6/pi^2) * hbar^2 W0 ln(W0)    / S
#     rough62 : 2(1-ln2) * theta    * hbar^2 W0 ln(W0/62) / S
# Usage: python3 density4_dil.py p g S trials seed1 [seed2 ...]   (stdlib only, deterministic)
import math, random, sys
from collections import Counter

p, g, S, trials = map(int, sys.argv[1:5])
seeds = [int(x) for x in sys.argv[5:]] or [1]
Y = -(-2 * p // g)
D = (0, 1, 3, 7, 15, 31)
pos = sorted(set(Y * i + (i * i) % p for i in range(p)))
sites = sorted(63 * c + d for c in pos for d in D)
H = Counter()
for a in range(len(sites)):
    sa = sites[a]
    for b in range(a + 1, len(sites)):
        H[sites[b] - sa] += 1
W0 = max(H)
P = sum(H.values())
hbar = P / W0

PR = [q for q in range(2, 63) if all(q % r for r in range(2, int(q ** .5) + 1))]
def rough(n):
    return all(n % q for q in PR)
def isprime(n):
    if n < 2:
        return False
    r = 2
    while r * r <= n:
        if n % r == 0:
            return False
        r += 1
    return True

fams = {
    'all': list(range(S, 2 * S)),
    'rough62': [s for s in range(S, 2 * S) if rough(s)],
    'prime': [s for s in range(S, 2 * S) if isprime(s)],
}
K1 = 2 * (1 - math.log(2))
pred = {
    'all': K1 * (6 / math.pi ** 2) * hbar ** 2 * W0 * math.log(W0) / S,
    'rough62': K1 * (len(fams['rough62']) / S) * hbar ** 2 * W0 * math.log(W0 / 62) / S,
    'prime': 0.0 if S > W0 else float('nan'),
}

def C(si, sj):
    G = math.gcd(si, sj)
    a, b = sj // G, si // G
    m = max(a, b)
    c = 0
    u = 1
    while m * u <= W0:
        c += H.get(a * u, 0) * H.get(b * u, 0)
        u += 1
    return c

def q(xs, f):
    return xs[min(len(xs) - 1, int(f * len(xs)))]

print(f"p={p} g={g} Y={Y} positions={len(pos)} sites={len(sites)} W0={W0} pairs P={P} "
      f"hbar=P/W0={hbar:.4f} S={S} trials/seed={trials} seeds={seeds}")
for name, fam in fams.items():
    print(f"family {name}: |F|={len(fam)} theta=|F|/S={len(fam)/S:.4f} predicted mean={pred[name]:.4f}")
    allv = []
    for sd in seeds:
        rnd = random.Random(sd * 1000003 + len(name))
        v = []
        for _ in range(trials):
            si, sj = rnd.sample(fam, 2)
            v.append(C(si, sj))
        allv += v
        v.sort()
        mean = sum(v) / len(v)
        nz = sum(1 for x in v if x)
        print(f"  seed {sd}: mean={mean:10.4f} ratio={mean / pred[name] if pred[name] else float('nan'):7.3f} "
              f"nonzero={nz}/{len(v)} q50={q(v, .5)} q90={q(v, .9)} q99={q(v, .99)} q999={q(v, .999)} max={v[-1]}")
    allv.sort()
    mean = sum(allv) / len(allv)
    nz = [x for x in allv if x]
    nzs = (f"nonzero: n={len(nz)} median={q(nz, .5)} q10={q(nz, .1)} q90={q(nz, .9)}" if nz else "nonzero: none")
    print(f"  pooled: n={len(allv)} mean={mean:.4f} ratio={mean / pred[name] if pred[name] else float('nan'):.3f} "
          f"q50={q(allv, .5)} q99={q(allv, .99)} q999={q(allv, .999)} max={allv[-1]}; {nzs}")
