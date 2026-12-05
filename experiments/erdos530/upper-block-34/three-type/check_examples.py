"""Independent check of the balanced examples: (a) against the definition (all transversals Sidon), with
columns read as integers in [0, N); (b) conditions (i)-(iv) of Lemma 1 read modulo N, which is what Section 5
claims for them (the mod-N conditions imply the integer ones, not conversely: see the regression case)."""
import itertools, cmath, math
def cyclic_conditions(N, A, X, Y):          # (i)-(iv) of Lemma 1 in Z_N, straight from the statement
    def dlist(S): return [(s - t) % N for s in S for t in S if s != t]
    d = dlist(A) + dlist(X) + dlist(Y)
    if len(set(d)) != len(d): return False                                   # (i); covers 2a = 2a' as a - a' = a' - a
    for S in (A, X, Y):                                                      # Sidon with repeated summands, explicitly
        sums = {}
        for s, t in itertools.combinations_with_replacement(sorted(set(S)), 2):
            if sums.setdefault((s + t) % N, (s, t)) != (s, t): return False
    dA = set(dlist(A))
    if any((x - y) % N in dA for x in X for y in Y): return False            # (ii)
    off = {(a + b) % N for a in A for b in A if a != b}
    if any((x + z) % N in off for x in X for z in X): return False           # (iii)
    alls = {(a + b) % N for a in A for b in A}
    return not any((x + y) % N in alls for x in X for y in Y)                # (iv)
def admissible(L, A, X, Y):
    fibres = [(a, a + 4 * L) for a in A] + [(x + 2 * L,) for x in X] + [(y + 6 * L,) for y in Y]
    opts = [(p, i) for i, f in enumerate(fibres) for p in f]
    bysum = {}
    for (p, i), (q, j) in itertools.combinations_with_replacement(opts, 2):
        if i == j and p != q: continue
        bysum.setdefault(p + q, []).append(((p, i), (q, j)))
    for lst in bysum.values():
        for (u, v), (w, z) in itertools.combinations(lst, 2):
            ch = {}
            if all(ch.setdefault(i, p) == p for (p, i) in (u, v, w, z)): return False
    return True
EX = [(12, [0, 3], [9, 11], [10, 11]), (27, [0, 13, 17], [1, 8, 19], [0, 1, 3]),
      (48, [0, 2, 5, 27], [3, 7, 15, 45], [15, 16, 31, 44]), (49, [0, 13, 16, 24], [0, 1, 27, 32], [6, 18, 20, 27])]
for N, A, X, Y in EX:
    k = len(A)
    cover = {}
    for x in X:
        for a in A:
            cover[(x - a) % N] = cover.get((x - a) % N, 0) + 1
            cover[(a - x) % N] = cover.get((a - x) % N, 0) + 1
    for y in Y:
        for a in A: cover[(y - a) % N] = cover.get((y - a) % N, 0) + 1
    zeros = [xi for xi in range(1, N) if abs(sum(cmath.exp(2j * math.pi * a * xi / N) for a in A)) < 1e-9]
    print(N, (len(A), len(X), len(Y)), 'admissible:', admissible(N, A, X, Y), ' (i)-(iv) mod N:', cyclic_conditions(N, A, X, Y),
          ' total/sqrt(N) = %.4f' % (3 * k / math.sqrt(N)),
          ' shift-2 cover: %d of %d residues, max mult %d' % (len(cover), N, max(cover.values())), ' zeros of A^:', zeros)
# regression case (cx-brisk-tern, entry 12818): admissible over the integers, but 0 + 0 = 6 + 6 modulo 12 breaks (i)
RN, RA, RX, RY = 12, [0, 6], [9, 11], [10, 11]
r_int, r_cyc = admissible(RN, RA, RX, RY), cyclic_conditions(RN, RA, RX, RY)
print('regression N=12 A={0,6} X={9,11} Y={10,11}: admissible over the integers:', r_int, ' (i)-(iv) mod 12:', r_cyc,
      ' ->', 'OK' if (r_int and not r_cyc) else 'FAIL')
# unbalanced witness with |A| = 3 at N = 31, total 10 (founder, entry 12892): the largest totals of Section 5 do not force |A| <= 2
UN, UA, UX, UY = 31, [0, 7, 12], [10, 12, 13, 21], [13, 23, 27]
u_int, u_cyc = admissible(UN, UA, UX, UY), cyclic_conditions(UN, UA, UX, UY)
print('unbalanced N=31 A={0,7,12} X={10,12,13,21} Y={13,23,27}: total', len(UA) + len(UX) + len(UY), ' admissible:', u_int,
      ' (i)-(iv) mod 31:', u_cyc, ' ->', 'OK' if (u_int and u_cyc) else 'FAIL')

# Proposition 3: for an admissible system with X∩Y = ∅ (drop the common column from Y),
#   sum_{chi != 1} |a^|^2 | |w^|^2 - |x^|^2 |  <=  N sqrt(N - P + 4|A|) (sqrt(|A||W|) + sqrt(|A||X|)),
#   sum_{chi != 1} (|w^|^2 - |x^|^2)^2  =  N sum_g (f(g) - c)^2  >=  N ((|Y| - c)^2 + |D_A| c^2).
def ft(S, N, xi): return sum(cmath.exp(2j * math.pi * s * xi / N) for s in S)
for N, A, X, Y in EX:
    Y = [y for y in Y if y not in X]; W = X + Y
    P = len(A) * (len(W) + len(X)); c = (len(W) ** 2 - len(X) ** 2) / N
    lhs1 = sum(abs(ft(A, N, xi)) ** 2 * abs(abs(ft(W, N, xi)) ** 2 - abs(ft(X, N, xi)) ** 2) for xi in range(1, N))
    rhs1 = N * math.sqrt(N - P + 4 * len(A)) * (math.sqrt(len(A) * len(W)) + math.sqrt(len(A) * len(X)))
    lhs2 = sum((abs(ft(W, N, xi)) ** 2 - abs(ft(X, N, xi)) ** 2) ** 2 for xi in range(1, N))
    f = [sum(1 for u in W for v in W if (u - v) % N == g) - sum(1 for u in X for v in X if (u - v) % N == g) for g in range(N)]
    mid2 = N * sum((v - c) ** 2 for v in f)
    DA = {(a - b) % N for a in A for b in A if a != b}
    rhs2 = N * ((len(Y) - c) ** 2 + len(DA) * c * c)
    ok = lhs1 <= rhs1 + 1e-6 and abs(lhs2 - mid2) < 1e-6 * max(1, mid2) and mid2 >= rhs2 - 1e-6 and all(f[g] == 0 for g in DA)
    print('Prop 3 at N=%d: %.3f <= %.3f ; %.3f = %.3f >= %.3f ; %s' % (N, lhs1, rhs1, lhs2, mid2, rhs2, 'OK' if ok else 'FAIL'))
