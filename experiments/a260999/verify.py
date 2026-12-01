"""Independent checks for the Z_n Sidon table (pure Python, no symmetry
breaking beyond translation).  python3 verify.py LOG [LOG...]
1. every logged witness is a Sidon set in Z_n (unordered sums a+b, a<=b, distinct);
2. maxima recomputed from scratch for small n (translation fix 0 only);
3. logged values agree across logs that overlap (two different search codes)."""
import sys, re, time

def is_sidon(S, n):
    seen = set()
    S = sorted(set(x % n for x in S))
    for i, a in enumerate(S):
        for b in S[i:]:
            s = (a + b) % n
            if s in seen: return False
            seen.add(s)
    return True

def max_sidon(n, cap):
    """largest Sidon set in Z_n containing 0 (translation is a symmetry), plain DFS."""
    best = [1]
    def rec(S, sums, start):
        if len(S) > best[0]: best[0] = len(S)
        if best[0] >= cap: return
        if len(S) + (n - start) <= best[0]: return
        for y in range(start, n):
            new = [(y + a) % n for a in S] + [(2 * y) % n]
            if len(set(new)) == len(new) and not (set(new) & sums):
                rec(S + [y], sums | set(new), y + 1)
                if best[0] >= cap: return
    rec([0], {0}, 1)
    return best[0]

rows = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        m = re.match(r"(\d+) (\d+) \[([\d,]*)\]", line)
        if not m: continue
        n, k = int(m.group(1)), int(m.group(2))
        W = [int(x) for x in m.group(3).split(",")]
        assert len(set(W)) == k and is_sidon(W, n), (fn, n)
        if n in rows: assert rows[n] == k, ("disagreement", n, rows[n], k, fn)
        rows[n] = k
print("witnesses ok and logs consistent for", len(rows), "values of n")
LIMIT = int(__import__("os").environ.get("BRUTE_N", "45"))
t = time.time()
for n in range(3, LIMIT + 1):
    if n in rows:
        v = max_sidon(n, rows[n] + 1)
        assert v == rows[n], ("brute force mismatch", n, v, rows[n])
print("brute force agrees for 3 <= n <=", LIMIT, "(%.1fs)" % (time.time() - t))
