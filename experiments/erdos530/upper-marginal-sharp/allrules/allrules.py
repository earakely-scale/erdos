"""All-rules search for the clique value in the blow-up form (NOTES.md §3, §4, §9). [numerical]

Question (blow-up identity of §3): for a graph H, retention pi in (0,1)^n, weights w >= 0 and
ANY rule F (a map T -> independent subset of T), is
    R = sum_i w_i rho_i g_i^2 / alpha_w(H) <= 1,   rho_i = pi_i (2 - pi_i),
    g_i = P(i in F(T) | i in T),  T ~ product(pi)?
R is convex in the rule (as a vector of indicator values), so its maximum over all rules is
attained at a deterministic rule, and linearising at the current g shows the best response is an
MWIS rule for the weights c_i = w_i rho_i g_i / pi_i (a maximum-c-weight independent subset of T,
ties broken by a fixed vertex order). We alternate best responses from several starts (local maxima
over ALL rules), then hill-climb pi (and w unless unit) with the rule re-optimised at every step.

Usage: python3 -B allrules.py SEED GRAPH...   (CAP env var caps pi, default 0.999)
Graphs: Cn, co-Cn, petersen, rand:n:p:seed.  Prints one line per (graph, unit weights or not) and a
final line with the largest R seen.  Floating point throughout: evidence, not proof.
"""
import os
import sys
import numpy as np

CAP = float(os.environ.get('CAP', '0.999'))
rng = np.random.default_rng(int(sys.argv[1]) if __name__ == "__main__" and len(sys.argv) > 1 else 1)


def graph(name):
    if name.startswith("C"):
        n = int(name[1:]); E = [(i, (i + 1) % n) for i in range(n)]
    elif name.startswith("co-C"):
        n = int(name[4:]); C = {frozenset((i, (i + 1) % n)) for i in range(n)}
        E = [(i, j) for i in range(n) for j in range(i + 1, n) if frozenset((i, j)) not in C]
    elif name == "petersen":
        n = 10
        E = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
            [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    elif name.startswith("rand"):
        _, n, p, s = name.split(":"); n = int(n); r = np.random.default_rng(int(s))
        E = [(i, j) for i in range(n) for j in range(i + 1, n) if r.random() < float(p)]
    else:
        raise SystemExit(f"unknown graph {name}")
    return n, E


def setup(n, E):
    """IS: bitmasks of the independent sets; M[T, k]: IS[k] is a subset of T."""
    adj = np.zeros(n, dtype=np.int64)
    for a, b in E:
        adj[a] |= 1 << b; adj[b] |= 1 << a
    IS = [m for m in range(1 << n) if all(not (m >> i & 1) or not (adj[i] & m) for i in range(n))]
    IS = np.array(IS, dtype=np.int64)
    Ts = np.arange(1 << n, dtype=np.int64)
    M = (IS[None, :] & ~Ts[:, None]) == 0            # IS subset of T
    bits = ((Ts[:, None] >> np.arange(n)) & 1).astype(float)   # T x n
    ISbits = ((IS[:, None] >> np.arange(n)) & 1).astype(float)  # IS x n
    return IS, M, bits, ISbits


def sample_rules(n, M, ISbits, samples, rng, gap_min=1e-10):
    """Distinct MWIS_c rules F_c(T) = argmax_{I indep, I subset of T} c(I) for SAMPLED c > 0.

    Half the samples are exponential c, half are integer c in {1,2,3} (near-degenerate weights,
    to reach rules whose cone is thin), each plus a 1e-6 random perturbation.  A sample is kept
    only if for EVERY T the best score beats the second best by > gap_min (far above rounding),
    so each kept rule is a genuine generic max-c rule.  Returns (dict of rules, number skipped).
    The count is a sampled lower bound on the number of generic MWIS rules, not an enumeration."""
    rules, skipped = {}, 0
    for s in range(samples):
        c = rng.exponential(size=n) if s % 2 else rng.integers(1, 4, n).astype(float)
        c = c + 1e-6 * rng.random(n)
        S = np.where(M, (ISbits @ c)[None, :], -np.inf)
        top2 = np.sort(S, axis=1)[:, -2:]
        if (top2[:, 1] - top2[:, 0]).min() <= gap_min:
            skipped += 1
            continue
        F = np.argmax(S, axis=1)
        rules[F.tobytes()] = F
    return rules, skipped


def evaluate(pi, w, c, M, bits, ISbits):
    PT = np.prod(np.where(bits > 0, pi, 1 - pi), axis=1)
    sc = ISbits @ c + 1e-12 * ISbits @ (np.arange(len(c))[::-1])   # tie-break by index
    S = np.where(M, sc[None, :], -np.inf)
    F = np.argmax(S, axis=1)
    g = (PT[:, None] * ISbits[F]).sum(0) / pi
    rho = pi * (2 - pi)
    return float((w * rho * g * g).sum()), g


def best_rule(pi, w, M, bits, ISbits, starts=6):
    best = (-1, None)
    for s in range(starts):
        c = rng.random(len(pi)) if s else w.copy()
        last = None
        for _ in range(50):
            val, g = evaluate(pi, w, c, M, bits, ISbits)
            if last is not None and val <= last + 1e-13:
                break
            last = val
            c = w * pi * (2 - pi) * g / pi
        if val > best[0]:
            best = (val, c.copy())
    return best


def alpha_w(w, ISbits):
    return float((ISbits @ w).max())


def search(name, iters, unit):
    n, E = graph(name)
    IS, M, bits, ISbits = setup(n, E)
    top = (0, None)
    for it in range(iters):
        pi = rng.uniform(0.05, CAP, n)
        w = np.ones(n) if unit else rng.uniform(0.1, 1, n)
        val, c = best_rule(pi, w, M, bits, ISbits)
        r = val / alpha_w(w, ISbits)
        step = 0.2
        for _ in range(150):
            pi2 = np.clip(pi + step * rng.normal(size=n), 1e-3, CAP)
            w2 = w if unit else np.clip(w + step * rng.normal(size=n), 1e-3, None)
            v2, c2 = best_rule(pi2, w2, M, bits, ISbits, starts=3)
            r2 = v2 / alpha_w(w2, ISbits)
            if r2 > r:
                pi, w, r, c = pi2, w2, r2, c2
            else:
                step *= 0.97
        if r > top[0]:
            top = (r, (pi.round(4).tolist(), w.round(4).tolist(), c.round(4).tolist()))
    print(f"{name:14s} unit={unit} n={n} |E|={len(E)} max R = {top[0]!r}  at {top[1]}", flush=True)
    return top[0]


if __name__ == "__main__":
    worst = max(search(name, 12, unit) for name in sys.argv[2:] for unit in (True, False))
    print(f"CAP={CAP} largest R over all graphs: {worst!r}  <= 1 + 1e-9: {worst <= 1 + 1e-9}")
