"""Check the derived conditions (i)-(iv) for the three-type system (04)|2|6 against the
definition (every transversal of the fibres is a Sidon set), on random small systems."""
import itertools, random, sys

def admissible(L, A, X, Y):
    # fibres: list of option tuples
    fibres = [(a, a + 4 * L) for a in A] + [(x + 2 * L,) for x in X] + [(y + 6 * L,) for y in Y]
    opts = [(p, i) for i, f in enumerate(fibres) for p in f]
    bysum = {}
    for (p, i), (q, j) in itertools.combinations_with_replacement(opts, 2):
        if i == j and p != q:
            continue  # two options of one fibre are never chosen together
        bysum.setdefault(p + q, []).append(((p, i), (q, j)))
    for s, lst in bysum.items():
        for (u, v), (w, z) in itertools.combinations(lst, 2):
            chosen = {}
            ok = True
            for (p, i) in (u, v, w, z):
                if chosen.setdefault(i, p) != p:
                    ok = False
            if ok:
                return False
    return True

def derived(L, A, X, Y):
    A, X, Y = sorted(A), sorted(X), sorted(Y)
    def diffs(S):
        d = [s - t for s in S for t in S if s != t]
        return d
    dA, dX, dY = diffs(A), diffs(X), diffs(Y)
    allD = dA + dX + dY
    if len(set(allD)) != len(allD):
        return False                                   # (i)
    sA = set(dA)
    if any((x - y) in sA for x in X for y in Y):
        return False                                   # (ii)
    offA = {a + b for a in A for b in A if a != b}
    allA = {a + b for a in A for b in A}
    if any((x + z) in offA for x in X for z in X):
        return False                                   # (iii)
    if any((x + y) in allA for x in X for y in Y):
        return False                                   # (iv)
    return True

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n = bad = adm = 0
for _ in range(60000):
    L = random.randint(3, 14)
    def rs(kmax):
        return set(random.sample(range(L), random.randint(0, min(kmax, L))))
    A, X, Y = rs(4), rs(4), rs(4)
    a, d = admissible(L, A, X, Y), derived(L, A, X, Y)
    n += 1; adm += a
    if a != d:
        bad += 1
        if bad < 5: print("MISMATCH", L, sorted(A), sorted(X), sorted(Y), a, d)
print("systems", n, "admissible", adm, "mismatches", bad)

# exhaustive small case: every triple of subsets of [0, L) for L = 1..6
def subsets(L):
    for m in range(1 << L):
        yield {c for c in range(L) if m >> c & 1}
for L in range(1, 7):
    n = bad = adm = 0
    for A in subsets(L):
        for X in subsets(L):
            for Y in subsets(L):
                a, d = admissible(L, A, X, Y), derived(L, A, X, Y)
                n += 1; adm += a; bad += (a != d)
    print("exhaustive L =", L, "systems", n, "admissible", adm, "mismatches", bad)
