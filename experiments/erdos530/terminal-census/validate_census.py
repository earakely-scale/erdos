"""census.holes and census.odd_antiholes against brute force over all vertex subsets of random small graphs, and the
exact non-h-perfection certificates on W5, W7, C̄7, C̄9 (census self-test)."""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import census  # noqa: E402


def is_cycle(S, adj):
    S = set(S)
    if any(len(adj[v] & S) != 2 for v in S): return False
    return len(census.components(S, {v: adj[v] & S for v in S})) == 1


rng = random.Random(7)
graphs = 0
for trial in range(300):
    n = rng.randint(5, 11); p = rng.choice([0.2, 0.3, 0.45, 0.6])
    adj = {v: set() for v in range(n)}
    for a, b in itertools.combinations(range(n), 2):
        if rng.random() < p: adj[a].add(b); adj[b].add(a)
    U = set(range(n))
    got = census.holes(U, adj, n)
    assert len(got) == len(set(got))
    want = {frozenset(S) for k in range(4, n + 1) for S in itertools.combinations(range(n), k) if is_cycle(S, adj)}
    assert set(got) == want, (adj, got, want)
    comp = {v: U - adj[v] - {v} for v in U}
    for k in (7, 9):
        ga = set(census.odd_antiholes(U, adj, k))
        wa = {frozenset(S) for S in itertools.combinations(range(n), k) if is_cycle(S, comp)}
        assert ga == wa
    graphs += 1


def G(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    return adj


for k in (5, 7, 9):
    W = G(k + 1, [(i, (i + 1) % k) for i in range(k)] + [(i, k) for i in range(k)])
    r = census.hperfect_report(range(k + 1), W)
    assert r['certified'] == 'NOT h-perfect' and r['wheels_antiholes'] == {'W%d' % k: 1}
for k in (7, 9):
    A = G(k, [(i, j) for i in range(k) for j in range(i + 1, k) if (j - i) % k not in (1, k - 1)])
    r = census.hperfect_report(range(k), A)
    assert r['certified'] == 'NOT h-perfect' and r['wheels_antiholes'] == {'C%dbar' % k: 1}
for k in (5, 7, 9, 11):
    C = G(k, [(i, (i + 1) % k) for i in range(k)])
    assert census.hperfect_report(range(k), C)['certified'] == 'h-perfect'
print(f"validate_census: holes/antiholes == brute force on {graphs} random graphs; W5/W7/W9, C̄7/C̄9 certified "
      f"non-h-perfect by exact points; C5..C11 certified h-perfect")
