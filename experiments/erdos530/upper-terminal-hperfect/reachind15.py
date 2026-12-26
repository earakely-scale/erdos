"""REACHIND15 (Erdos #530, BOUND P5t, t-2393b64a33): REACHIND13 section 4 [open].

  1. The core X = {2,4,5,6,7}, labels (depth order) len 1, sum 12, sum 6, len 2: mu(len 2) = 2 = min(r_s, r_d) and
     Gamma = R = 5.  (H), (Z-free), (G1), the in-scope condition, beta not in |Lambda| and the hypotheses of
     Theorem B' (section 3 of the note) are evaluated on reachind.active_layout at every T in [673, 675].
  2. The family X = {+-5^i : 1 <= i <= n}: mu = n, r_s = n, r_d = 2, Gamma >= R, and (G2') = l^2 - 1 at T = l^2 - n.
  3. Theorem F: for T < l^2, Q* nonempty and (G2*) imply s_{q0} >= 1 at the shallowest queried label q0, so (NQ*)
     fails.  Tested on REACHIND13's 44 cores, the core of part 1 (all label orders) and seeded random cores, with
     EVERY stray vector s in {0,1,2}^K, sigma_P = 0 (the most favourable case for (G2*)); (G2') is counted beside it.
  4. REACHIND13's 44 cores with their actual strays: which mixed runs meet (NQ*) and (G2').
  5. Exact runs of the core of part 1 at T = 674, 675 with reachind12.exact (refiner unchanged), in two processes.

Imports induced_term, reachind, reachind10, reachind12, reachind13 unchanged.  Deterministic; timings on stderr only.
"""
import io
import random
import sys
import time
import traceback
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import induced_term as it
from reachind import active_layout
from reachind10 import sweep, residual_sets, lam
import reachind12
from reachind12 import classes, in_scope, exact, ELL, M, T4
from reachind13 import z_values

L2 = ELL ** 2
CORE = [2, 4, 5, 6, 7]
LABELS = [("T", 1), ("R", 12), ("R", 6), ("T", 2)]
TAG = "core {2,4,5,6,7}"


def peaks(X):
    rs = max(Counter(u + v for u, v in combinations(X, 2)).values())
    rd = max(Counter(abs(u - v) for u, v in combinations(X, 2)).values())
    return rs, rd


def gamma0(single, mu, labels):
    """max_{c != q} single_c + mu_q: Gamma without the stray term s^o_q >= 0."""
    return max(single[c] + mu[q] for c in labels for q in labels if c != q)


def layout_checks(X, labels, T):
    """(H), (Z-free), (G1) and the in-scope condition on active_layout; returns max load of G[X] and s^o."""
    C, I, rec, pads, cls, shift, dummy = active_layout(X, labels, T, M)
    A = M // 12
    rho = [abs(v) for v in X]
    comp = {frozenset(e) for c in labels for e in cls[c]}
    XP = set(X)
    for c in labels:
        for p in pads[c]:
            XP |= set(p)
            comp.add(frozenset(p))
    rho += [abs(v) for v in XP]
    for i, c in enumerate(labels, 1):
        f, g = rec[c]
        kg = i if c[0] == "R" else -i
        rho += [abs(f + i * A), abs(g - kg * A)]
    assert 4 * (max(rho) + 1) < A, "(H)"
    for k, v in labels:                                    # (Z-free): every pair of X u P with a label is a completion
        for y in XP:
            w = v - y if k == "R" else y + v
            if w != y and w in XP:
                assert frozenset((y, w)) in comp, "(Z-free)"
    deg = Counter(v for e in {frozenset(e) for c in labels for e in cls[c]} for v in e)
    assert max(deg.values()) < ELL, "(G1)"
    assert in_scope(X, labels) and 3 * (2 * len(labels) - 1) < L2
    assert 149 not in lam(*residual_sets(labels, pads)), "beta not in |Lambda|: sigma^P = 0 (REACHIND10)"
    s0 = [len([z for z in z_values(i, labels) if z in XP]) for i in range(1, len(labels) + 1)]
    return max(deg.values()), 4 * (max(rho) + 1), A, s0


def greedy(X, labels, T, s0):
    """Theorem B's greedy Q* (Proposition 1 for s_c) with (NQ*), (G2*), (G2') and V** of (G3*), stray terms aside."""
    K = len(labels)
    cls, _, x, single, mu = classes(X, labels)
    rs, rd = peaks(X)
    rels = {e: [labels.index(c) for c in it.rels(*sorted(e), labels)] for c in labels for e in cls[c]}
    m = [max(0, T - single[c]) for c in labels]
    b = lambda i, Q: sum(1 for r in rels.values() if i in r and any(j in Q for j in r))
    Q, live, s_at = set(), {}, {}
    for i in reversed(range(K)):
        s_at[i] = s0[i] if 2 * i + 1 < K and 2 * i + 1 not in Q else 0      # c_{i+1}'s deep index is 2(i+1)
        live[i] = x[labels[i]] + m[i] - b(i, Q) + s_at[i]
        if live[i] >= L2:
            Q.add(i)
    nq = all(s_at[i] == 0 for i in Q)
    base = max([2] + [x[labels[i]] + m[i] - b(i, Q) for i in range(K) if i not in Q])
    term = lambda r: rs + rd - 2 + sum(m[j] + 1 for j in r if j not in Q)
    old = max([base] + [term(r) for r in rels.values()])
    new = max([base, rs + rd - 2] + [term(r) for r in rels.values() if not any(j in Q for j in r)])
    V = max(base, max((len(X) - 1) * (rs + rd - 2) // 3 + sum(m[j] + 1 for e, r in rels.items() if z in e
                                                             for j in r if j not in Q) for z in X))
    return sorted(i + 1 for i in Q), nq, old, new, V, [live[i] for i in range(K)]


def theorem_f(X, labels, tally):
    """All T below l^2 at which Q* can be nonempty, all s in {0,1,2}^K."""
    K = len(labels)
    cls, _, x, single, mu = classes(X, labels)
    assert max(x.values()) < L2 and min(x.values()) >= 1
    rs, rd = peaks(X)
    rels = {e: [labels.index(c) for c in it.rels(*sorted(e), labels)] for c in labels for e in cls[c]}
    ec = [[rels[e] for e in cls[c]] for c in labels]
    xs, sg = [x[c] for c in labels], [single[c] for c in labels]
    for T in range(L2 - max(mu.values()) - 2, L2):
        m = [max(0, T - v) for v in sg]
        for s in product(range(3), repeat=K):
            Q = set()
            for i in reversed(range(K)):
                b = sum(1 for r in ec[i] if any(j in Q for j in r))
                if xs[i] + m[i] - b + s[i] >= L2:
                    Q.add(i)
            tally["runs"] += 1
            if not Q:
                continue
            tally["nonempty Q*"] += 1
            un = [i for i in range(K) if i not in Q]
            P = max([2] + [xs[i] + m[i] - sum(1 for r in ec[i] if any(j in Q for j in r)) for i in un]
                    + [rs + rd - 2 + sum(m[j] + 1 for j in r if j not in Q) for r in rels.values()])
            q0 = min(Q)
            free = [r for r in rels.values() if not any(j in Q for j in r)]
            Pn = max([2] + [xs[i] + m[i] - sum(1 for r in ec[i] if any(j in Q for j in r)) for i in un]
                     + [rs + rd - 2 + sum(m[j] + 1 for j in r) for r in free])
            assert Pn <= P or not un
            if s[q0] == 0 and un and Pn < L2 and all(s[i] == 0 for i in Q):
                tally["mixed, s = 0 on Q*, (G2') holds"] += 1
            if P < L2:
                tally["(G2*) holds"] += 1
                assert s[q0] >= 1, "Theorem F"
            if s[q0] == 0:
                tally["s_q0 = 0"] += 1
                assert P >= L2, "Theorem F (contrapositive)"


def random_core(rng):
    while True:
        X = sorted(rng.sample(range(1, rng.choice([10, 16, 30])), rng.randint(4, 7)))
        if rng.random() < .6:
            c = X[0] + X[-1]
            X = sorted(set(X) | {c - v for v in X})
        sums = sorted({u + v for u, v in combinations(X, 2)})
        lens = sorted({v - u for u, v in combinations(X, 2)})
        K = rng.randint(2, 4)
        ns = rng.randint(1, K)
        if ns > len(sums) or K - ns > len(lens):
            continue
        labels = [("R", v) for v in rng.sample(sums, ns)] + [("T", v) for v in rng.sample(lens, K - ns)]
        rng.shuffle(labels)
        return X, labels


def exact_run(T):
    """reachind12.exact, unchanged.  Its refiner call is recorded by a pass-through wrapper, because exact asserts
    "(G2*) fails => some rule-4 No", which REACHIND12 does not prove; when only that assertion trips we go on with
    the recorded refiner output."""
    kept, orig = {}, reachind12.refine

    def keep(*args, **kw):
        kept["out"] = orig(*args, **kw)
        kept["C"] = args[0]
        return kept["out"]

    reachind12.refine = keep
    buf, tripped = io.StringIO(), False
    try:
        with redirect_stdout(buf):
            exact(TAG, CORE, LABELS, T)
    except AssertionError as err:
        line = traceback.extract_tb(err.__traceback__)[-1].line
        assert line == 'assert g2 or tags.get("4no", 0) > 0', line
        tripped = True
    finally:
        reachind12.refine = orig
    U, adj, F, E, origin, steps, _ = kept["out"]
    _, _, rec, pads, cls, shift, _ = active_layout(CORE, LABELS, T, M)
    sh = lambda e: frozenset(v + shift for v in e)
    owner = {v + shift: i for i, c in enumerate(LABELS, 1) for v in rec[c]}
    Q = [owner[v] for v in F[::2]]
    assert all(owner[F[2 * i]] == owner[F[2 * i + 1]] == q for i, q in enumerate(Q))
    want = {sh(e) for q in Q for e in list(cls[LABELS[q - 1]]) + pads[LABELS[q - 1]]}
    no = sum((t if isinstance(t, str) else t[0]) == "4no" for t in origin.values())
    extra = sorted(sorted(v - shift for v in e) for e in E - want)
    shaped = E == want and steps == len(Q) + 1 and set(kept["C"]) == U | set(F)
    return dict(T=T, out=buf.getvalue(), tripped=tripped, Q=Q, no=no, extra=extra, shaped=shaped, steps=steps,
                bad=sum(any(v in owner for v in e) for e in E), nE=len(E))


def main():
    t0 = time.time()
    print("# REACHIND15 (t-2393b64a33): a core with Gamma >= R, Theorems F and B', l = 26 (T4 = 676)")
    print(f"1. X = {CORE}, labels (c_1..c_4) = len 1, sum 12, sum 6, len 2")
    cls, _, x, single, mu = classes(CORE, LABELS)
    rs, rd = peaks(CORE)
    lst = lambda d: [d[c] for c in LABELS]
    assert (rs, rd) == (2, 3) and mu[("T", 2)] == 2 == min(rs, rd) and gamma0(single, mu, LABELS) == rs + rd
    edges = sorted(sorted(e) for e in {e for c in LABELS for e in cls[c]})
    print(f"  x={lst(x)} single={lst(single)} mu={lst(mu)} r_s={rs} r_d={rd} R={rs + rd}")
    print(f"  G[X]: {len(edges)} edges {edges}")
    for T in range(673, 676):
        d, B4, A, s0 = layout_checks(CORE, LABELS, T)
        Gamma = max(single[c] + mu[q] + s0[LABELS.index(q)] for c in LABELS for q in LABELS if c != q)
        assert s0 == [0] * 4 and Gamma == rs + rd
        Q, nq, old, new, V, live = greedy(CORE, LABELS, T, s0)
        assert Q == {673: [], 674: [4], 675: [4]}[T] and nq
        assert (new < L2) == (T == 674) and old >= L2 and V + 3 * 56 < ELL ** 3
        print(f"  T={T}: (H) 4B={B4} < A={A}; (Z-free) ok; (G1) Delta={d} < 26; s^o={s0}; Gamma={Gamma} >= R={rs + rd}; "
              f"Q*={Q} live={live}; (NQ*) holds; (G2*) max={old} {'<' if old < L2 else '>='} 676; "
              f"(G2') max={new} {'<' if new < L2 else '>='} 676; V**<={V}+168")
    print("2. family X = {+-5^i : i <= n}, labels len 5^2 - 5, len 2*5^i (i <= n), sum 0 (deepest)")
    for n in range(2, 9):
        X = sorted(s * 5 ** i for i in range(1, n + 1) for s in (1, -1))
        lab = [("T", 20)] + [("T", 2 * 5 ** i) for i in range(1, n + 1)] + [("R", 0)]
        _, _, _, sg, m = classes(X, lab)
        assert peaks(X) == (n, 2) and m[("R", 0)] == n and sg[("T", 20)] == 2 and gamma0(sg, m, lab) == n + 2
        Q, nq, old, new, V, _ = greedy(X, lab, L2 - n, [0] * len(lab))
        assert Q == [n + 2] and nq and new == L2 - 1 and old >= L2 and V + 168 < ELL ** 3
    print("  n = 2..8: r_s = n, r_d = 2, mu(sum 0) = n, single(len 20) = 2, Gamma_0 = n + 2 = R; at T = 676 - n with")
    print("  s = 0: Q* = {sum 0}, (G2') max = 675 < 676, (G2*) fails (combinatorial data only, no layout built)")
    print("3. Theorem F, every T in [l^2 - max mu - 2, l^2 - 1], every s in {0,1,2}^K")
    cores = [(sorted(s), l) for _, _, _, s, l in it.rows()] + [(X, l) for _, X, l in sweep() if in_scope(X, l)]
    n, a, b, s, l = next(it.rows())
    cores.append((sorted(s), [l[0], l[2], l[1], l[3]]))
    assert len(cores) == 44
    rng = random.Random(15)
    groups = [("REACHIND13's 44 cores", cores),
              ("the core of part 1, all 24 label orders", [(CORE, list(p)) for p in permutations(LABELS)]),
              ("1500 random cores (seed 15)", [random_core(rng) for _ in range(1500)])]
    for name, group in groups:
        tally = Counter()
        big = 0
        for X, labels in group:
            theorem_f(X, labels, tally)
            _, _, _, sg, m = classes(X, labels)
            big += gamma0(sg, m, labels) >= sum(peaks(X))
        print(f"  {name}: Gamma_0 >= R on {big}; " + ", ".join(f"{k}: {tally[k]}" for k in
              ("runs", "nonempty Q*", "s_q0 = 0", "(G2*) holds", "mixed, s = 0 on Q*, (G2') holds")) + "; no violation")
    print("4. REACHIND13's 44 cores, actual strays, T in [l^2 - max mu - 1, l^2 - 1]")
    t4 = Counter()
    for X, labels in cores:
        for T in range(L2 - max(classes(X, labels)[4].values()) - 1, L2):
            _, _, rec, pads, _, _, _ = active_layout(X, labels, T, M)
            XP = set(X) | {v for c in labels for p in pads[c] for v in p}
            s0 = [len([z for z in z_values(i, labels) if z in XP]) for i in range(1, len(labels) + 1)]
            Q, nq, old, new, V, _ = greedy(X, labels, T, s0)
            t4["runs"] += 1
            if Q:
                assert len(Q) < len(labels) and old >= L2
                t4["mixed"] += 1
                t4["(NQ*)"] += nq
                t4["(G2')"] += new < L2
                t4["both"] += nq and new < L2
    assert t4["mixed"] == 26, "REACHIND13's count"
    print("  " + ", ".join(f"{k}: {t4[k]}" for k in ("runs", "mixed", "(NQ*)", "(G2')", "both")))
    print(f"  [parts 1-4: {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    print("5. exact runs of the core of part 1 (refiner unchanged) at T = 674, 675", flush=True)
    with ProcessPoolExecutor(2) as ex:
        res = list(ex.map(exact_run, (674, 675)))
    for r in res:
        print(r["out"], end="")
        print(f"  => T={r['T']}: Q*={r['Q']}, steps={r['steps']}, edges={r['nE']}, on recorded sites={r['bad']}, "
              f"rule-4 'No'={r['no']}, edges outside the completions of Q*={r['extra']}, REACHIND-shaped={r['shaped']}, "
              f"exact's 'No' assertion tripped={r['tripped']}")
        assert r["shaped"] == (not r["no"]) and r["Q"] == [4]
    assert res[0]["shaped"] and not res[0]["bad"], "T = 674: Theorem B' applies"
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
