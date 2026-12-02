"""Generate D ⊆ Z_m instances (density ≈ 4/9 unless noted) for maxsidon.c.
Usage: python3 families.py M1 M2 ... > instances.txt
Each line: "<family> m |D| d_1 ... d_k". Deterministic (fixed seeds)."""
import math, random, sys

def interval(m):
    return list(range(round(4 * m / 9)))

def rand(m, seed):
    r = random.Random(1000 * m + seed)
    return sorted(r.sample(range(m), round(4 * m / 9)))

def residues(m):
    # union of 4 of the 9 residue classes mod 9 (needs 9 | m); density 4/9
    if m % 9:
        return None
    return [x for x in range(m) if x % 9 in (0, 1, 3, 7)]

def residues2(m):
    # union of residue classes mod 3 {0}, plus every other element of class 1
    # (density 1/3 + 1/6 = 1/2), needs 6 | m
    if m % 6:
        return None
    return [x for x in range(m) if x % 3 == 0 or x % 6 == 1]

def mian_chowla(n):
    s = []
    diffs = set()
    x = 0
    while len(s) < n:
        x += 1
        nd = {x - y for y in s}
        if len(nd) == len(s) and not (nd & diffs):
            s.append(x); diffs |= nd
    return s

def compress(A, m, seed):
    """Random-phase map of the #530 note: x_a = a m θ + η, keep {x_a} < 1/2,
    image ⌊x_a⌋ mod m, one point per fibre. Returns the image D."""
    r = random.Random(7919 * m + seed)
    th, eta = r.random(), r.random()
    img = set()
    for a in A:
        x = a * m * th + eta
        if x - math.floor(x) < 0.5:
            img.add(math.floor(x) % m)
    return sorted(img)

def main():
    for m in map(int, sys.argv[1:]):
        N = round(4 * m / 3)          # optimum m = 3N/4 of the 0.385 proof
        fams = [("interval", interval(m)), ("residues9", residues(m)),
                ("residues6", residues2(m))]
        fams += [(f"random{s}", rand(m, s)) for s in range(3)]
        fams += [(f"phase_interval{s}", compress(range(N), m, s)) for s in range(2)]
        mc = mian_chowla(N)
        fams += [(f"phase_sidon{s}", compress(mc, m, s)) for s in range(2)]
        for name, D in fams:
            if D is None:
                continue
            print(name, m, len(D), *D)

main()
