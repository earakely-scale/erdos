"""CHAIN2 checker (Erdos #530, P1f): two refinements in a row, Theta(n^2) heavy-pair five-wheels survive.

Usage: python3 -B chain2.py <dir of reach_fastrefine.py> p l L table2 [far|near]
  far (default): helper spacing c = 2 max(core)+1; near: c = 4 span(D')+3 (ambient-range scale).
  stdout is deterministic (timings go to stderr).
  D'  = first n=6p sites of the ruler x_i=(20q+1)i+10(i^2 mod q), q the least prime >= n (Sidon incl. doubles).
  K6 packing S_{a,b} = {6((a+bk) mod p)+k : k<6}, a,b in Z_p: p^2 index 6-sets, pairwise sharing <= 1 index.
  wheel W_{a,b} = base + D'[S_{a,b}]: rim = slots 0..4 (cyclic), hub = slot 5; I = rim slots 0 and 2.
  booster = one pair {base, base+g} per wheel EDGE gap g.   helpers = T-1 translates K + c*z + D', z in ruler set.
Asserts every structural claim by exact counting, then replays stage 1 (ordinary, level l) and stage 2
(table2, level L) with the accepted refiner and asserts that all p^2 wheels survive as isolated induced W5s.
"""
import itertools, sys, time
from collections import Counter
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path.insert(0, sys.argv[1])
from reach_fastrefine import refine, thresholds, additive_quads


def isprime(x):
    return x >= 2 and all(x % d for d in range(2, int(x ** 0.5) + 1))


def ruler(n):
    q = n
    while not isprime(q): q += 1
    return [(20 * q + 1) * i + 10 * (i * i % q) for i in range(n)]


def sidon_incl_doubles(X):
    s = [a + b for a, b in itertools.combinations_with_replacement(X, 2)]
    return len(s) == len(set(s))


p, l1, L2, table2 = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
MODE = sys.argv[6] if len(sys.argv) > 6 else 'far'; assert MODE in ('far', 'near')
NEAR = MODE != 'far'   # helper spacing c = 4 span+3 (ambient-range scale)
assert isprime(p) and p >= 7
T = thresholds(L2, table2)[3]          # stage-2 T4
n = 6 * p
Dp = ruler(n); span = Dp[-1]
assert sidon_incl_doubles(Dp)
S = [tuple(sorted(6 * ((a + b * k) % p) + k for k in range(6))) for a in range(p) for b in range(p)]
# slot order: slot k holds index 6*((a+bk)%p)+k, so sorting by k keeps slots; rebuild in slot order
S = [tuple(6 * ((a + b * k) % p) + k for k in range(6)) for a in range(p) for b in range(p)]
assert all(len(set(A) & set(B)) <= 1 for A, B in itertools.combinations(S, 2))
t = len(S); assert t == p * p
EDGES = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
DIAG = [(i, (i + 2) % 5) for i in range(5)]
blocks = [[Dp[i] for i in c] for c in S]
blocks += [[0, abs(Dp[c[j]] - Dp[c[i]])] for c in S for i, j in EDGES]
nb = len(blocks); assert nb == 11 * t
B = ruler(nb); BLK = 4 * span + 1
Z = ruler(T - 1); assert sidon_incl_doubles(Z)
T1a, T2a, T3a, T4a, T5a = thresholds(l1, "ordinary")
T1b, T2b, T3b, T4b, T5b = thresholds(L2, table2)


def build(keep):
    """Sites of the kept groups (group k = wheel block k and booster blocks t+10k..t+10k+9) plus helpers."""
    core, wheels, boost, gid = [], [], [], {}
    for k in sorted(keep):
        for bi in [k] + [t + 10 * k + e for e in range(10)]:
            pts = [BLK * B[bi] + o + 1 for o in blocks[bi]]; core += pts
            for v in pts: gid[v] = k
            if bi == k: wheels.append(pts)
            else: boost.append(tuple(pts))
    cmax = max(core)
    c = 4 * span + 3 if NEAR else 2 * cmax + 1; assert c > 2 * span
    K = 2 * cmax + 1
    H = [K + c * z + d for z in Z for d in Dp]
    assert min(H) > 2 * cmax and min(H) - cmax > span      # core-core sums < core-helper sums < helper-helper sums
    C = sorted(set(core) | set(H)); assert len(C) == len(core) + len(H) == 26 * len(keep) + (T - 1) * n
    return core, wheels, boost, gid, H, C


def loads(C):
    Q = additive_quads(C)
    load = Counter(); vload = Counter()
    for q in Q:
        for pr in itertools.combinations(q, 2): load[pr] += 1
        for v in q: vload[v] += 1
    return Q, load, vload


t0 = time.time()
keep = set(range(t)); rounds = 0
while True:
    rounds += 1
    core, wheels, boost, gid, H, C = build(keep)
    Q, load, vload = loads(C)
    wpairs = {tuple(sorted((w[i], w[j]))) for w in wheels for i, j in EDGES}
    bpairs = set(boost)
    bad = set()
    for w in wheels:
        if any(load[tuple(sorted((w[i], w[j])))] < T for i, j in EDGES) or \
           any(load[tuple(sorted((w[i], w[j])))] != T - 1 for i, j in DIAG): bad.add(gid[w[0]])
    bad |= {gid[pr[0]] for pr in bpairs if load[pr] != T}
    for pr, x in load.items():
        if x >= T and (pr[0] in gid or pr[1] in gid) and pr not in wpairs and pr not in bpairs:
            bad |= {gid[v] for v in pr if v in gid}
    nb_pre = len(bad)
    vb = {gid[v] for v in core if vload[v] >= min(T5a, T5b)}
    bad |= vb
    if bad: print(f"  bad groups: {nb_pre} by pair loads, {len(vb)} by site load >= {min(T5a, T5b)} "
                  f"(max core site load {max(vload[v] for v in core)})", flush=True)
    if not bad: break
    raise AssertionError(("structured placement must need no alteration", len(bad)))
    keep -= bad
    print(f"alteration round {rounds}: deleted {len(bad)} groups, {len(keep)} left", flush=True)
tk = len(keep); assert 2 * tk >= t
coreset = set(core)
# target: rim slots 0 and 2 of the kept wheels, pruned greedily to a Sidon set (incl. doubles)
I, sums = [], set()
for v in [w[0] for w in wheels] + [w[2] for w in wheels]:
    new = {v + u for u in I} | {2 * v}
    if new & sums: continue
    I.append(v); sums |= new
assert sidon_incl_doubles(I)
print(f"p={p} n={n} span(D')={span} (<= 21 n^2) groups kept {tk}/{t} after {rounds - 1} alteration rounds, |I|={len(I)}, "
      f"|C|={len(C)} core={len(core)} helpers={len(H)} max(C)={max(C)} stage1 ordinary l={l1} stage2 {table2} L={L2} T4={T}",
      flush=True)
assert span <= 21 * n * n
kind = Counter(sum(v in coreset for v in q) for q in Q)
# all-core four-sets: exactly one per wheel edge (the edge and its booster); all-helper: the rectangles
assert kind[4] == 10 * t, kind
assert kind[0] == (n * (n - 1) // 2) * ((T - 1) * (T - 2) // 2), kind
assert kind[1] == kind[3] == 0, kind
# mixed: core pair + helper pair of the same gap; each of the 15 pairs of each wheel and each booster has T-1
assert kind[2] == 25 * t * (T - 1), kind
assert len(Q) == kind[4] + kind[2] + kind[0]
for w in wheels:
    for i, j in EDGES: assert load[tuple(sorted((w[i], w[j])))] >= T if NEAR else load[tuple(sorted((w[i], w[j])))] == T
    for i, j in DIAG: assert load[tuple(sorted((w[i], w[j])))] == T - 1
stray = max(load[pr] for pr in load if pr[0] in coreset and pr not in wpairs and pr not in bpairs)
print(f"kinds {dict(kind)}; max load of a core-touching pair other than wheel edges/boosters: {stray} (< T4={T})")
assert stray < T
mixed_max = max(load[pr] for pr in load if (pr[0] in coreset) != (pr[1] in coreset))
core_vmax = max(vload[v] for v in core)
print(f"four-sets {len(Q)}: all-core {kind[4]}, mixed {kind[2]}, all-helper {kind[0]}; max pair load {max(load.values())}"
      f" (< l^2={T4a}), max vertex load {max(vload.values())} (< l^3={T5a}); max mixed-pair load {mixed_max},"
      f" max core vertex load {core_vmax}", flush=True)
assert max(load.values()) < T4a and max(vload.values()) < T5a
assert mixed_max < T4b and core_vmax < T5b and 5 < T1b
U1, adj1, F1, E1, _, s1, nq1 = refine(C, I, l1, table="ordinary")
assert nq1 == len(Q) and s1 == 1 and len(U1) == len(C) and not F1 and not E1
print(f"stage 1: {s1} step, U1 = C, F1 empty, no edges", flush=True)
print(f"stage 1 done at {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
U2, adj2, F2, E2, org2, s2, nq2 = refine(sorted(U1), I, L2, table=table2)
assert not F2
iso = 0
for w in wheels:
    assert all(v in U2 for v in w)
    for i, j in EDGES: assert w[j] in adj2[w[i]] and org2[frozenset((w[i], w[j]))] == '4no'
    for i, j in DIAG: assert w[j] not in adj2[w[i]]
    iso += all(adj2[v] <= set(w) for v in w)
assert iso == tk
assert all(o == '4no' for o in org2.values())
# published counts (CHAIN2.md section 5 table): (p, l, L, table2, mode) -> (four-sets, stage-2 steps, |U2|, edges)
PUBLISHED = {(7, 12, 6, 'ordinary', 'far'): (555660, 2639, 1730, 580),
             (7, 12, 6, 'ordinary', 'near'): (555660, 2639, 1730, 580),
             (11, 14, 6, 'ordinary', 'near'): (1383360, 8605, 3732, 1660)}
row = (p, l1, L2, table2, MODE)
if row in PUBLISHED:
    assert (len(Q), s2, len(U2), len(E2)) == PUBLISHED[row], (len(Q), s2, len(U2), len(E2))
print(f"stage 2: {s2} steps, |U2|={len(U2)}, F2 empty, {len(E2)} edges all 4no; "
      f"{tk}/{tk} kept wheels induced W5 and isolated", flush=True)
print("published counts asserted" if row in PUBLISHED else "row not in the published table", flush=True)
print(f"stage 2 done at {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
