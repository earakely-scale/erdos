"""Independent exact test of the upper-push Lemma 1 / (6) / Lemma 2 chain on small integer site sets.

For random site sets U in [M] (|U| <= 9), random graphs G on U, and several selection rules on
Bernoulli-q induced subgraphs, compute in exact rationals:
  p_v               inclusion probabilities of the selected independent set,
  (3)  sum w p^2 <= d(q) alpha_w(G)  for unit weights and for the endpoint weights of A0,
  (6)  per independent S: w(S) <= 2|A0| + 2 V_S + D_S, where V_S = sum_d (r_S(d)-1)_+ and
       D_S = sum_{d in A_S} c_d + sum_{d not in A_S} (c_d - 2)_+ is the exact least number of
       cross incidences (S x (U\\S)) to discard so that distances avoid A_S and occur <= 2 times,
  chain 2 sum_{d>0} (R(d)-1)_+ <= 2V + D with V = max_S V_S, D = max_S D_S (any S; we use the
       max of 2V_S + D_S, which is what (6) actually needs),
  (5)  (sum p)^2 <= d (M+b) (1 + (|U| + 2V + D)/b) at the b minimising the right side.
Usage: python3 -B verify_chain.py SEED TRIALS   (from upper-push/; standard library only)
"""
import random, sys
from fractions import Fraction as Fr
from itertools import combinations

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def d_of(q):
    return q * (2 + q ** 3) / 3


def main(seed, trials):
    rnd = random.Random(seed)
    checks = 0
    worst = {"L1unit": 0.0, "L1A0": 0.0, "six": 0.0, "chain": 0.0, "five": 0.0}
    for trial in range(trials):
        n = rnd.randint(2, 9)
        M = rnd.randint(n, 3 * n)
        sites = sorted(rnd.sample(range(1, M + 1), n))
        pe = rnd.random() * 0.6
        adj = [0] * n
        for i, j in combinations(range(n), 2):
            if rnd.random() < pe:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        full = (1 << n) - 1
        ind = [S for S in range(1 << n) if all(not (S >> v & 1) or not (adj[v] & S) for v in range(n))]
        members = {S: [v for v in range(n) if S >> v & 1] for S in range(1 << n)}

        def diffs(S):
            r = {}
            for a, b in combinations(members[S], 2):
                dd = abs(sites[a] - sites[b])
                r[dd] = r.get(dd, 0) + 1
            return r

        def cross(S):
            c = {}
            for v in members[S]:
                for z in range(n):
                    if not (S >> z & 1):
                        dd = abs(sites[v] - sites[z])
                        c[dd] = c.get(dd, 0) + 1
            return c

        VS, DS, AS = {}, {}, {}
        for S in ind:
            r = diffs(S)
            c = cross(S)
            AS[S] = set(r)
            VS[S] = sum(x - 1 for x in r.values() if x > 1)
            DS[S] = sum(cnt if dd in AS[S] else max(0, cnt - 2) for dd, cnt in c.items())
        budget = max(2 * VS[S] + DS[S] for S in ind)
        alpha = max(len(members[S]) for S in ind)
        order = list(range(n)); rnd.shuffle(order)
        rank = {v: i for i, v in enumerate(order)}
        prio = [rnd.random() for _ in range(n)]

        def maxcard(host):  # max cardinality, ties by vertex order
            return max((S for S in ind if S & host == S), key=lambda S: (len(members[S]), -S))

        def maxcard_rev(host):
            return max((S for S in ind if S & host == S), key=lambda S: (len(members[S]), S))

        def greedy(host):
            S = 0
            for v in order:
                if host >> v & 1 and not (adj[v] & S):
                    S |= 1 << v
            return S

        def heavy(host):  # max weight under random priorities
            return max((S for S in ind if S & host == S), key=lambda S: (sum(prio[v] for v in members[S]), S))

        rules = {"maxcard": maxcard, "maxcard_rev": maxcard_rev, "greedy": greedy, "heavy": heavy}
        for q in (Fr(1, 64), Fr(1, 10), Fr(1, 3), Fr(1, 2), Fr(4, 5), Fr(19, 20)):
            dq = d_of(q)
            pr = [q ** len(members[h]) * (1 - q) ** (n - len(members[h])) for h in range(1 << n)]
            for name, rule in rules.items():
                sel = [rule(h) for h in range(1 << n)]
                p = [sum(pr[h] for h in range(1 << n) if sel[h] >> v & 1) for v in range(n)]
                assert all(0 <= x <= q for x in p)
                # (3), unit weights
                lhs = sum(x * x for x in p)
                assert lhs <= dq * alpha, (trial, name, q)
                worst["L1unit"] = max(worst["L1unit"], float(lhs / (dq * alpha)))
                # R(d) for s = p / sqrt(d): work with R*d = sum p_u p_v to stay rational
                Rd = {}
                for a, b in combinations(range(n), 2):
                    dd = abs(sites[a] - sites[b])
                    Rd[dd] = Rd.get(dd, 0) + p[a] * p[b]
                A0 = {dd for dd, val in Rd.items() if val > dq}
                w = [sum(1 for z in range(n) if z != v and abs(sites[z] - sites[v]) in A0) for v in range(n)]
                alpha_w = max(sum(w[v] for v in members[S]) for S in ind)
                lhsw = sum(w[v] * p[v] * p[v] for v in range(n))
                assert lhsw <= dq * alpha_w, (trial, name, q, "A0 weights")
                if alpha_w:
                    worst["L1A0"] = max(worst["L1A0"], float(lhsw / (dq * alpha_w)))
                # (6) per independent set
                for S in ind:
                    wS = sum(w[v] for v in members[S])
                    rhs = 2 * len(A0) + 2 * VS[S] + DS[S]
                    assert wS <= rhs, (trial, name, q, S)
                    if rhs:
                        worst["six"] = max(worst["six"], wS / rhs)
                # chain: 2 sum (R-1)_+ <= 2V + D, i.e. 2 sum (Rd - dq)_+ <= dq * budget
                ex = 2 * sum(val - dq for val in Rd.values() if val > dq)
                assert ex <= dq * budget, (trial, name, q, "chain")
                if budget:
                    worst["chain"] = max(worst["chain"], float(ex / (dq * budget)))
                # (5) at the best b: (sum p)^2 <= dq (M+b)(1 + K/b), K = |U| + budget;
                # min over b>0 of (M+b)(1+K/b) is (sqrt(M)+sqrt(K))^2 at b = sqrt(MK)
                K = n + budget
                tot = sum(p)
                bound_sq = float(dq) * (M ** 0.5 + K ** 0.5) ** 2
                assert float(tot) ** 2 <= bound_sq * (1 + 1e-12), (trial, name, q, "five")
                worst["five"] = max(worst["five"], float(tot) ** 2 / bound_sq)
                checks += 1
    print(f"seed {seed}: {checks} (graph, q, rule) cases, 0 failures; worst ratios",
          {k: round(v, 5) for k, v in worst.items()})


if __name__ == "__main__":
    if len(sys.argv) != 3 or not all(a.isdigit() for a in sys.argv[1:]) or int(sys.argv[2]) < 1:
        sys.exit("usage: python3 -B verify_chain.py SEED TRIALS  (nonnegative SEED, TRIALS >= 1)")
    main(int(sys.argv[1]), int(sys.argv[2]))
