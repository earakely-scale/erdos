"""Exact integer verifier for the superposition certificate of (10) (24/25 plan, W5c).

Standard library only.  Reads row.json (written by generate.py).

Box form.  G = gamma B^T B + d I with gamma = 1/576, d = 3, B the length-72 window
matrix (window v covers nodes v..v+71, windows v = -71..n).  For integers H_v put
h = H / C.  For every u >= 0 on the nodes 0..n,
    u^T G u + 2 Z^T u >= 2 sum u - gamma |h|^2 - (1/d) sum_j (1 - gamma (B^T h)_j - Z_j)_+^2
(expand gamma |B u - h|^2 >= 0 and complete the square at each node), with
Z_j = (25/4) w_{j-i}.  So the case (n, i) of (10) holds as soon as
    gamma |h|^2 + (1/d) sum_j (...)_+^2 <= n/12 - 2 - 1/50,
which in integers is  LHS = 600 (27648 sum H_v^2 + sum_j (R_j)_+^2)
                   <= RHS = (50 n - 1212) * 15925248 * C^2,
    R_j = 2304 C - 4 S_j - 25 C k_{j-i},  S_j = sum_{v=j-71}^{j} H_v,
    k_t = (72 - |t|)_+ + 1728 [t = 0].
Slack (in the units of (10)) = (RHS - LHS) / (600 * 15925248 * C^2).

Witnesses.  Left arm a = i, right arm b = n - i; by the reflection j -> n - j only
a <= b is needed.  Generic witness: H = 6C + dE (left end, windows -71..0)
+ mirror of dE (right end) + dC shifted to the centre (windows i-71..i), deviations
added where they overlap.  Arms a < A (= len(LC)): H = 6C + LC[a] (windows -71..a+K[a])
+ mirror of dE.

Stretching (proved in NOTES.md): if H_v = 6C for v in [p-71, p-1] and i >= p+71,
inserting one window of height 6C and one node at p gives a witness for
(n+1, i+1) whose LHS grows by exactly 600*1327104*C^2 = the growth of RHS.
The conditions persist, so one checked case covers all larger left arms; the
right side is the same after reflection.

Coverage (a <= b, a + b >= 150):
  a >= T, b >= T            from (T, T) with both cuts;
  A <= a < T <= b           from (a, T) with the right cut;
  A <= a <= b < T           direct;
  a < A: b < T + K[a] direct, b >= T + K[a] from (a, T + K[a]) with the right cut.

Run: python3 -B verify.py [--replay NMAX]
"""

import json
import sys

SPAN = 72
MIN_N = 150


def kern(t):
    t = abs(t)
    return max(SPAN - t, 0) + (1728 if t == 0 else 0)


def lhs_rhs(H, n, i, C):
    assert len(H) == n + SPAN
    prefix = [0]
    for x in H:
        prefix.append(prefix[-1] + x)
    pos = 0
    for j in range(n + 1):
        s = prefix[j + SPAN] - prefix[j]          # windows j-71 .. j
        r = 2304 * C - 4 * s - 25 * C * kern(j - i)
        if r > 0:
            pos += r * r
    lhs = 600 * (27648 * sum(x * x for x in H) + pos)
    rhs = (50 * n - 1212) * 15925248 * C * C
    return lhs, rhs


def generic(row, n, i):
    C, dE, dC = row["C"], row["dE"], row["dC"]
    H = [6 * C] * (n + SPAN)
    for k, x in enumerate(dE):                    # left end, index = w + 71
        if k < n + SPAN:
            H[k] += x
            H[n + SPAN - 1 - k] += x              # mirror
    for k, x in enumerate(dC):                    # windows i-71..i -> index i..i+71
        if 0 <= i + k < n + SPAN:
            H[i + k] += x
    return H


def special(row, n, a):
    C, dE, prof = row["C"], row["dE"], row["LC"][str(a)]
    H = [6 * C] * (n + SPAN)
    for k, x in enumerate(prof):
        if k < n + SPAN:
            H[k] += x
    for k, x in enumerate(dE):
        H[n + SPAN - 1 - k] += x
    return H


def left_cut(H, n, i, C):
    """Some p with H_v = 6C on windows p-71..p-1 (indices p..p+70) and i >= p+71."""
    for p in range(SPAN, i - SPAN + 2):
        if all(H[p + k] == 6 * C for k in range(SPAN - 1)) and i >= p + SPAN - 1:
            return p
    return None


def right_cut(H, n, i, C):
    return left_cut(H[::-1], n, n - i, C)


def cases(row):
    """Yield (a, b, kind, witness-builder) for the finite checks."""
    T, A = row["T"], len(row["LC"])
    K = {int(a): k for a, k in row["K"].items()}
    yield T, T, "both", generic
    for a in range(A, T):
        yield a, T, "right", generic
        for b in range(max(a, MIN_N - a), T):
            yield a, b, "direct", generic
    for a in range(A):
        for b in range(max(a, MIN_N - a), T + K[a]):
            yield a, b, "direct", special
        yield a, T + K[a], "right", special


def build(row, kind_builder, a, b):
    n = a + b
    if kind_builder is generic:
        return generic(row, n, a)
    return special(row, n, a)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    with open("row.json") as f:
        row = json.load(f)
    C = row["C"]
    assert 600 * 1327104 == 50 * 15925248                     # growth per stretched node
    assert 27648 * 36 + 576 * 576 == 1327104                  # new window + new node
    assert sum(kern(t) for t in range(-SPAN + 1, SPAN)) == 576 * 12
    unit = 600 * 15925248 * C * C
    count = nodes = 0
    worst = None
    bases = {}
    for a, b, kind, builder in cases(row):
        n = a + b
        H = build(row, builder, a, b)
        lhs, rhs = lhs_rhs(H, n, a, C)
        assert lhs <= rhs, ("FAIL", a, b, kind, (rhs - lhs) / unit)
        if kind in ("right", "both"):
            assert right_cut(H, n, a, C) is not None, ("no right cut", a, b)
            bases[a] = rhs - lhs
        if kind == "both":
            assert left_cut(H, n, a, C) is not None, ("no left cut", a, b)
        count += 1
        nodes += n + 1
        if worst is None or rhs - lhs < worst[0]:
            worst = (rhs - lhs, a, b, kind)
    print(f"{count:,} checked cases ({nodes:,} nodes), least slack "
          f"{worst[0] / unit:.6f} at arms ({worst[1]}, {worst[2]}) [{worst[3]}]")
    print(f"generic stretched slack {bases[row['T']] / unit:.6f}; "
          f"least base slack {min(bases.values()) / unit:.6f}")

    if len(sys.argv) > 2 and sys.argv[1] == "--replay":
        # Independent cross-check: assemble the witness of every case directly
        # (no stretching) and compare with the claimed base slack.
        nmax = int(sys.argv[2])
        T, A = row["T"], len(row["LC"])
        K = {int(a): k for a, k in row["K"].items()}
        replayed = 0
        for n in range(MIN_N, nmax + 1):
            for a in range(0, n // 2 + 1):
                b = n - a
                H = special(row, n, a) if a < A else generic(row, n, a)
                lhs, rhs = lhs_rhs(H, n, a, C)
                assert lhs <= rhs, ("replay FAIL", n, a)
                stretched = (a < A and b >= T + K[a]) or (a >= A and b >= T)
                if stretched:
                    base = bases[min(a, T)] if a >= A else bases[a]
                    assert rhs - lhs == base, ("stretch mismatch", n, a)
                replayed += 1
        print(f"replay: all {replayed:,} cases with {MIN_N} <= n <= {nmax} pass; "
              "stretched ones equal their base slack exactly")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
