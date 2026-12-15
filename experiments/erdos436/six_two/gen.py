# Erdős #436 six_two: the `Pr`, `stages` and `tree` blocks of ErdosSwarm/Erdos436SixTwo.lean, and
# the sharpness witness `w` of experiments/erdos436/six_two/CheckSixTwo.lean. Standard library only.
# Usage (from the repository root): python3 -I experiments/erdos436/six_two/gen.py > stages.lean
# stdout: `def Pr`, `def stages` and `def tree`, as pasted into the module (the docstrings and the
# `open CT in` line are not printed). Each stage is sorted by how often the tree hits its pairs.
# stderr: the DFS over the 277-smooth pairs (n, n + 1), n <= B, closes at B = 202124 and fails at
# B = 202123; the pruned stages (first hit per node) close too; w hits only n = 202124; with the
# primes <= 271 alone the search fails at B = 202124.
import sys

K = 6          # ZMod 6
B = 202124     # n <= B, n + 1 <= B + 1
PMAX = 277
PLESS = 271    # the previous prime: the search fails with the primes <= PLESS


def primes_upto(m):
    return [q for q in range(2, m + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def smooth_stages(pmax, bound):
    """Stage i: the pairs (n, n + 1), 1 <= n <= bound, of pmax-smooth numbers whose larger prime
    index is i, each number as its sorted list of prime indices."""
    P = primes_upto(pmax)
    idx = {q: i for i, q in enumerate(P)}
    spf = list(range(bound + 2))
    for d in range(2, int((bound + 1) ** 0.5) + 1):
        if spf[d] == d:
            for m in range(d * d, bound + 2, d):
                if spf[m] == m:
                    spf[m] = d

    def fac(n):
        out = []
        while n > 1:
            q = spf[n]
            if q > pmax:
                return None
            out.append(idx[q])
            n //= q
        return out

    st = [[] for _ in P]
    for n in range(1, bound + 1):
        a, b = fac(n), fac(n + 1)
        if a is None or b is None:
            continue
        st[max(a + b)].append((tuple(a), tuple(b), n))
    return P, st


def ev(pre, l):
    return sum(pre[j] for j in l) % K


def dfs(st, bound, used=None):
    """True iff every assignment of values in ZMod K at the primes hits a pair with n <= bound.
    With `used`, records the first pair hit at each node."""
    nodes = 0

    def go(i, pre):
        nonlocal nodes
        nodes += 1
        if i == len(st):
            return False
        for c in range(K):
            p2 = pre + [c]
            hit = next((ab for ab in st[i] if ab[2] <= bound and ev(p2, ab[0]) == 0
                        and ev(p2, ab[1]) == 0), None)
            if hit is not None:
                if used is not None:
                    used.add((i, hit))
                continue
            if not go(i + 1, p2):
                return False
        return True

    return go(0, []), nodes


def tree(st):
    """The certificate tree: at each node, for each value c of the next prime, either
    `h k` (pair k of that prime's stage is hit) or a subtree for the following prime."""
    cnt = {}

    def build(i, pre):
        kids = []
        for c in range(K):
            p2 = pre + [c]
            k = next((k for k, ab in enumerate(st[i]) if ev(p2, ab[0]) == 0
                      and ev(p2, ab[1]) == 0), None)
            if k is not None:
                cnt[(i, k)] = cnt.get((i, k), 0) + 1
                kids.append(("h", k))
            else:
                assert i + 1 < len(st)
                kids.append(build(i + 1, p2))
        return ("n", kids)

    return build(0, []), cnt


def emit(t):
    if t[0] == "h":
        return f"h {t[1]}"
    return "n " + " ".join(f"({emit(u)})" for u in t[1])


def find(st, bound):
    """An assignment hitting no pair with n <= bound, or None."""
    def go(i, pre):
        if i == len(st):
            return pre
        for c in range(K):
            p2 = pre + [c]
            if not any(ab[2] <= bound and ev(p2, ab[0]) == 0 and ev(p2, ab[1]) == 0
                       for ab in st[i]):
                r = go(i + 1, p2)
                if r is not None:
                    return r
        return None
    return go(0, [])


def main():
    P, st = smooth_stages(PMAX, B)
    used = set()
    ok, nodes = dfs(st, B, used)
    print(f"B={B}: {ok} nodes {nodes} pairs {sum(map(len, st))}", file=sys.stderr)
    assert ok
    ok1, nodes1 = dfs(st, B - 1)
    print(f"B={B - 1}: {ok1} nodes {nodes1}", file=sys.stderr)
    assert not ok1
    pruned = [[ab for ab in s if (i, ab) in used] for i, s in enumerate(st)]
    okp, nodesp = dfs(pruned, B)
    print(f"pruned: {okp} nodes {nodesp} pairs {sum(map(len, pruned))}", file=sys.stderr)
    assert okp
    # reorder each pruned stage by how often its pairs are hit (cheap lookups in the kernel)
    _, cnt = tree(pruned)
    pruned = [sorted(s, key=lambda ab, i=i, s=s: -cnt.get((i, s.index(ab)), 0))
              for i, s in enumerate(pruned)]
    T, cnt2 = tree(pruned)
    leaves = sum(cnt2.values())
    cost = sum(v * (k + 1) for (i, k), v in cnt2.items())
    print(f"tree: leaves {leaves}, sum of (index + 1) over leaves {cost}", file=sys.stderr)
    w = find(st, B - 1)
    hits = [ab[2] for s in st for ab in s if ev(w, ab[0]) == 0 and ev(w, ab[1]) == 0]
    print("w =", w, file=sys.stderr)
    print("hits under w:", hits, file=sys.stderr)
    assert hits == [B]
    _, stl = smooth_stages(PLESS, B)
    okl, _ = dfs(stl, B)
    print(f"primes <= {PLESS} only, B={B}: {okl}", file=sys.stderr)
    assert not okl

    def L(t):
        return "[" + ", ".join(map(str, t)) + "]"

    print("def Pr : List ℕ := " + L(P))
    print()
    print("def stages : List (List (List ℕ × List ℕ)) := [")
    out = []
    for i, s in enumerate(pruned):
        out.append(f"  -- stage {i} (p = {P[i]})\n  ["
                   + ", ".join(f"({L(a)}, {L(b)})" for a, b, _ in s) + "]")
    print(",\n".join(out) + "]")
    print()
    print("def tree : CT := " + emit(T))


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
