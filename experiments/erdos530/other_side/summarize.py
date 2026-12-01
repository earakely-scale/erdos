"""Summarize results.jsonl: per N, the interval value, the worst family, and a check of the
interval values against optimal Golomb ruler lengths (OEIS A003022)."""
import json, sys, math, collections
G = [0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151, 177, 199, 216, 246]  # G[m], m marks
def interval_value(N): return max(m for m in range(1, len(G)) if G[m] <= N - 1)
rows = [json.loads(l) for l in open(sys.argv[1] if len(sys.argv) > 1 else "results.jsonl")]
byN = collections.defaultdict(list)
for r in rows: byN[r["N"]].append(r)
print("N  s([1,N])  Golomb  s/sqrtN  min_s_other  worst_other_families  timeouts")
for N in sorted(byN):
    R = byN[N]; iv = [r for r in R if r["family"] == "interval"][0]["s"]
    others = [r for r in R if r["family"] != "interval" and r["s"] is not None]
    m = min(r["s"] for r in others)
    worst = sorted(r["family"] for r in others if r["s"] == m)
    to = [r["family"] for r in R if r["s"] is None]
    assert iv == interval_value(N), (N, iv)
    print(N, iv, interval_value(N), round(iv / math.sqrt(N), 4), m, ",".join(worst), ",".join(to) or "-")
