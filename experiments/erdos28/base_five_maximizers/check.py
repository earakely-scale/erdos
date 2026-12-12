#!/usr/bin/env python3
"""Exact offline checks for the base-five {0,1,3} maximizer classification.

Standard library only. Run:  python3 -B check.py
R(n) = #{(x, y) : x + y = n, x and y have all base-five digits in {0, 1, 3}}.
Words are target digit strings read from the LEAST significant digit, padded
with zeros to length k, so the word w = w_1 ... w_k encodes n = sum w_i 5^(i-1).

Parts (see README.md):
  A. ordinary ordered pairs, k <= 7: every maximizing target n < 5^k and the
     maximum agree with the claimed words and values;
  B. the carry transitions, k <= 13: the maximum, the exact number of
     maximizing targets and the maximizing words themselves (backward search),
     and the Pareto frontier of the reachable carry columns;
  C. every finite computation used in the paper proof;
  D. the recursion of the proof, run as word algebra for k <= 60.
"""
import sys
import time
from itertools import product

DIGITS = (0, 1, 3)


def word_value(w):
    return sum(int(ch) * 5 ** i for i, ch in enumerate(w))


def claimed_words(k):
    if k == 0:
        return {""}
    if k == 1:
        return {"1", "3", "4"}
    if k % 2 == 0:
        return {"14" * (k // 2)}
    j = (k - 3) // 2
    return {"14" * i + "114" + "14" * (j - i) for i in range(j + 1)}


def claimed_max(k):
    if k == 0:
        return 1
    if k == 1:
        return 2
    if k % 2 == 0:
        return 6 ** (k // 2)
    return 14 * 6 ** ((k - 3) // 2)


def claimed_count(k):
    if k == 1:
        return 3
    if k % 2 == 0:
        return 1
    return (k - 3) // 2 + 1


# ---------------------------------------------------------------- part A
def part_a(kmax=7):
    print("A. ordinary ordered pairs of digit-family elements")
    for k in range(kmax + 1):
        Q = 5 ** k
        fam = [sum(d * 5 ** i for i, d in enumerate(ds)) for ds in product(DIGITS, repeat=k)]
        R = [0] * Q
        for x in fam:
            for y in fam:
                if x + y < Q:
                    R[x + y] += 1
        M = max(R)
        got = sorted(n for n in range(Q) if R[n] == M)
        want = sorted(word_value(w) for w in claimed_words(k))
        assert M == claimed_max(k), (k, M)
        assert got == want, (k, got, want)
        assert len(got) == claimed_count(k)
        print(f"  k={k}: |F cap [0,5^k)|={len(fam)}, max R={M}, maximizers n={got}")
    print("  part A ok")


# ---------------------------------------------------------------- part B
def step(r, p):
    a, c = p
    if r == 0:
        return (a, 2 * c)
    if r == 1:
        return (2 * a + c, a)
    if r == 2:
        return (a + 2 * c, c)
    if r == 3:
        return (2 * a + c, 0)
    return (2 * a + 2 * c, 0)


def pareto(points):
    pts = sorted(set(points), key=lambda p: (-p[0], -p[1]))
    out, best_c = [], -1
    for p in pts:
        if p[1] > best_c:
            out.append(p)
            best_c = p[1]
    return sorted(out)


def scale(m, P):
    return sorted((m * a, m * c) for a, c in P)


P3 = [(12, 6), (14, 0)]
P4 = [(28, 14), (30, 12), (36, 0)]


def frontier(k):
    """The claimed Pareto frontier P_k of the carry columns at length k."""
    if k == 0:
        return [(1, 0)]
    if k == 1:
        return [(2, 1)]
    if k == 2:
        return [(5, 2), (6, 0)]
    if k % 2 == 1:
        return scale(6 ** ((k - 3) // 2), P3)
    return scale(6 ** ((k - 4) // 2), P4)


def predecessors(r, s, level):
    """States p in `level` with step(r, p) == s."""
    a1, c1 = s
    if r == 0:
        cand = [(a1, c1 // 2)] if c1 % 2 == 0 else []
    elif r == 1:
        cand = [(c1, a1 - 2 * c1)] if a1 >= 2 * c1 else []
    elif r == 2:
        cand = [(a1 - 2 * c1, c1)] if a1 >= 2 * c1 else []
    elif r == 3:
        cand = [(a, a1 - 2 * a) for a in range(1, a1 // 2 + 1)] if c1 == 0 else []
    else:
        cand = ([(a, a1 // 2 - a) for a in range(1, a1 // 2 + 1)]
                if c1 == 0 and a1 % 2 == 0 else [])
    return [p for p in cand if p in level]


def words_to(s, k, levels):
    if k == 0:
        return [""] if s == (1, 0) else []
    out = []
    for r in range(5):
        for p in predecessors(r, s, levels[k - 1]):
            out += [w + str(r) for w in words_to(p, k - 1, levels)]
    return out


def part_b(kmax=13):
    print("B. carry transitions (1,0) -> step_{w_1} -> ... -> step_{w_k}")
    levels = [{(1, 0): 1}]
    for k in range(1, kmax + 1):
        nxt = {}
        for p, m in levels[-1].items():
            for r in range(5):
                q = step(r, p)
                nxt[q] = nxt.get(q, 0) + m
        levels.append(nxt)
    for k, L in enumerate(levels):
        assert sum(L.values()) == 5 ** k
        M = max(a for a, _ in L)
        tops = [p for p in L if p[0] == M]
        count = sum(L[p] for p in tops)
        words = sorted(w for p in tops for w in words_to(p, k, levels))
        assert len(words) == count
        assert M == claimed_max(k), (k, M)
        assert count == claimed_count(k), (k, count)
        assert set(words) == claimed_words(k), (k, words)
        assert pareto(L) == frontier(k), (k, pareto(L))
        if k >= 2:
            assert tops == [(M, 0)]
        shown = words if len(words) <= 4 else words[:2] + ["..."] + words[-1:]
        print(f"  k={k:2d}: states={len(L):6d} max R={M:6d} maximizers={count} "
              f"frontier={pareto(L)} words={shown}")
    print("  part B ok")


# ---------------------------------------------------------------- part C
def fmax(form, P):
    return max(form[0] * a + form[1] * c for a, c in P)


def argmax(form, P):
    m = fmax(form, P)
    return sorted(p for p in P if form[0] * p[0] + form[1] * p[1] == m)


A_ONLY, TOTAL, S31 = (1, 0), (1, 1), (3, 1)
# after the high digit r, the column (a, c) has first coordinate L_r . (a, c)
FIRST = {0: (1, 0), 1: (2, 1), 2: (1, 2), 3: (2, 1), 4: (2, 2)}
# and total L_r . (a, c)
TOT = {0: (1, 2), 1: (3, 1), 2: (1, 3), 3: (2, 1), 4: (2, 2)}


def part_c():
    print("C. finite computations in the proof")
    # Lemma 1: Pareto(images of P_k) = P_{k+1}; k <= 4 covers all k by scaling.
    for k in range(5):
        img = pareto(step(r, p) for p in frontier(k) for r in range(5))
        assert img == frontier(k + 1), (k, img)
        print(f"  Lemma 1, k={k}: Pareto(step images of {frontier(k)}) = {img}")
    assert frontier(5) == scale(6, P3) and frontier(6) == scale(6, P4)
    for k in range(3, 40):
        assert frontier(k + 2) == scale(6, frontier(k))
    # attainment: explicit words for every point of P_0..P_4
    witness = {"": (1, 0), "1": (2, 1), "11": (5, 2), "14": (6, 0), "141": (12, 6),
               "114": (14, 0), "1141": (28, 14), "1411": (30, 12), "1414": (36, 0)}
    for w, p in witness.items():
        s = (1, 0)
        for ch in w:
            s = step(int(ch), s)
        assert s == p and p in frontier(len(w))
    # prefixing the low digits 1, 4 multiplies the column by 6
    assert step(4, step(1, (1, 0))) == (6, 0)
    print("  Lemma 1 witnesses ok; P_{k+2} = 6 P_k for k >= 3")
    # The facts below are homogeneous, so k <= 6 covers every k (P_k for k >= 3
    # is a multiple of P_3 or P_4, and each relation compares P_{k-1}, P_k).
    for k in range(0, 7):
        P = frontier(k)
        M, T, S = fmax(A_ONLY, P), fmax(TOTAL, P), fmax(S31, P)
        assert M == claimed_max(k)
        if k >= 1:
            Pm = frontier(k - 1)
            # Step 1: M_k = 2 T_{k-1}; digits 1, 3 need (T_{k-1}, 0) reachable
            assert M == 2 * fmax(TOTAL, Pm)
            assert max(fmax(FIRST[r], Pm) for r in (0, 2)) < M
            # Step 2: T_k = S_{k-1} and only the digit 1 reaches it
            vals = {r: fmax(TOT[r], Pm) for r in range(5)}
            assert vals[1] == T and all(vals[r] < T for r in (0, 2, 3, 4)), (k, vals)
            # positive-weight forms: maximizer must be a frontier point
            assert TOT[1] == S31
        # M_k < T_k for k >= 1, so no word of length k >= 1 has a = T_k
        if k >= 1:
            assert M < T
        # the point with the largest first coordinate
        top = argmax(A_ONLY, P)
        assert len(top) == 1
        if k != 1:
            assert top[0][1] == 0
        # Step 3: maximizers of 3a + c
        sp = argmax(S31, P)
        if k == 1:
            assert sp == [(2, 1)]
        elif k % 2 == 0 and k >= 2:
            assert sp == [(M, 0)]
        elif k % 2 == 1 and k >= 3:
            assert sp == argmax(TOTAL, P) + [(M, 0)] and len(argmax(TOTAL, P)) == 1
            assert argmax(TOTAL, P)[0][1] > 0
        print(f"  k={k}: P={P} M={M} T={T} S={S} argmax(3a+c)={sp} "
              f"argmax(a+c)={argmax(TOTAL, P)}")
    print("  part C ok")


# ---------------------------------------------------------------- part D
def part_d(kmax=60):
    print("D. the proof's recursion as word algebra")
    A = {0: {""}, 1: {"1", "3", "4"}}
    Tw = {0: {""}, 1: {"1"}}       # words of maximal total a + c
    Sw = {0: {""}, 1: {"1"}}       # words of maximal 3a + c
    for k in range(2, kmax + 1):
        A[k] = {u + "4" for u in Tw[k - 1]}
        Tw[k] = {u + "1" for u in Sw[k - 1]}
        Sw[k] = A[k] | (Tw[k] if k % 2 == 1 else set())
    for k in range(kmax + 1):
        assert A[k] == claimed_words(k), k
        assert len(A[k]) == claimed_count(k)
    print(f"  A_k = claimed words and counts for all k <= {kmax}")
    print("  part D ok")


def main():
    t0 = time.time()
    part_c()
    part_d()
    part_a()
    part_b()
    print(f"all checks passed ({time.time() - t0:.1f} s, Python {sys.version.split()[0]})")


if __name__ == "__main__":
    main()
