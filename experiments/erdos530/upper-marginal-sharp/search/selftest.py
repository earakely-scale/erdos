#!/usr/bin/env python3
"""Self-test of cmax_search.py on the searched graphs of a results file: sample random generic
a > 0, build the rule "maximum cardinality, then largest a-weight" directly from its definition,
and compute its clique value at each q with an independent LP. The DFS enumerates every such
rule, so no sample may exceed the recorded worst value (up to 1e-7), and the sampled maximum
should come close to it. For a certify record (--budget fallback) the recorded worst is only a
lower bound, so there the test is that no sample exceeds 1 (up to 1e-7).
Usage: python3 selftest.py <results_nN.jsonl> [samples]"""
import json, sys
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog


def main():
    path = sys.argv[1]
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    rng = np.random.default_rng(1)
    bad = 0
    for line in open(path):
        rec = json.loads(line)
        if "skip" in rec:
            continue
        adj = rec["adj"]
        n = len(adj)
        I = [m for m in range(1 << n) if all(not (m >> u & 1 and adj[u] & m) for u in range(n))]
        maximal = [S for S in I if not any(T != S and T & S == S for T in I)]
        A = np.array([[(S >> u) & 1 for u in range(n)] for S in maximal], dtype=float)
        best = {q: 0.0 for q in rec["worst"]}
        for _ in range(K):
            a = rng.uniform(1, 2, n)
            cnt = np.zeros((n, n + 1))
            for X in range(1 << n):
                c = [S for S in I if not S & ~X]
                S = max(c, key=lambda S: (bin(S).count("1"), sum(a[u] for u in range(n) if S >> u & 1)))
                for v in range(n):
                    if S >> v & 1:
                        cnt[v, bin(X).count("1")] += 1
            for qs in rec["worst"]:
                q = float(Fr(qs))
                p = cnt @ np.array([q ** k * (1 - q) ** (n - k) for k in range(n + 1)])
                y = p * p * (2 - q) / q
                r = linprog(-y, A_ub=A, b_ub=np.ones(len(maximal)), bounds=[(0, None)] * n, method="highs")
                best[qs] = max(best[qs], -r.fun)
        certify = rec.get("mode") == "certify"
        for qs, v in best.items():
            # exact records: worst is the max over all rules; certify records: worst is only a lower
            # bound, and the record certifies that no rule exceeds 1 (+ 1e-9)
            lim = 1.0 if certify else rec["worst"][qs]
            if v > lim + 1e-7:
                bad += 1
                print("EXCEEDS", rec["adj"], qs, v, rec["worst"][qs], "certify" if certify else "exact")
        print(rec["adj"], rec.get("mode", "exact"), {qs: (round(best[qs], 6), rec["worst"][qs]) for qs in best})
    print("selftest", "FAIL" if bad else "PASS")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
