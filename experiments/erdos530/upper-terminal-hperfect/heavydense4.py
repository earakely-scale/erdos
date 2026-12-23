"""HEAVYDENSE4 checker (Erdos #530, P1l): HEAVYDENSE3's zero-stray layout plus CHAIN2 boosters and helpers,
replayed through ONE stage of the accepted refiner.

Usage: python3 -B heavydense4.py <dir of reach_fastrefine.py> p L table family [family ...]
  family: partial  no boosters; 5 partial helper translates (slots {i,i+1,5}) lift every wheel edge to >= T4
          rand   booster bases random distinct in [Delta_w+1, 2 Delta_w+1]  (range O(M))
          band   booster of wheel b, edge e: base u_b + (2 Delta_w + 1) r_{e+1}, r = ruler(11)  (range O(M))
          ruler  booster bases Delta_w+1+ruler(10t)  (Sidon incl. doubles; range ~ n^2 t^2)
stdout deterministic (timings to stderr).

Wheels: HEAVYDENSE3 section 2 (points (x,y), x in H, y in F_p; columns (s,j); base log(x+y theta) in F_{p^3}).
Slot j of wheel (x,y) is its column of coset j; rim = slots 0..4 (cyclic), hub = slot 5.
Sites Q u + d_i + 1, D' the CHAIN2/BOUND ruler with n = 6p, Q = 4 span(D') + 3 (class L).
Boosters: one 2-site block per wheel EDGE (slots k,l): Q v + d_{i_k} + 1, Q v + d_{i_l} + 1 (same columns as the
edge, so edge + booster is the designed four-set), v above every wheel base (lexicographic order: wheel edges first).
Helpers: K + Q z + d + 1, z in ruler(T4-1) (Sidon incl. doubles), d in D', K = 2 max(core) + 1 (CHAIN2 near spacing).
Target I = empty.  One refine stage at level L with the given table.
Asserted: class-L data, zero wheel-only strays, designed edge loads >= T4 and diagonal loads >= T4-1 at the start;
the stage output is re-classified exactly: a wheel counts iff all 6 sites are live, its edge set is exactly its
10 wheel edges (induced W5) and no edge leaves it (isolated).  The script prints the counts for each family.
"""
import itertools, os, random, sys, time
from collections import Counter, defaultdict
if not __debug__: raise RuntimeError("run with assertions enabled")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, sys.argv[1])
from reach_fastrefine import refine, thresholds, additive_quads          # accepted refiner
from heavydense import isprime, ruler, sidon_incl_doubles                 # accepted P1h helpers
from heavydense3 import layout, cubic_field                               # accepted P1j construction

EDGES = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
DIAG = [(i, (i + 2) % 5) for i in range(5)]


def build(p, T, family, keep=None):
    n = 6 * p
    W, S = layout(p); t = len(W)
    Dp = ruler(n); span = Dp[-1]; assert sidon_incl_doubles(Dp)
    Q = 4 * span + 3
    _, log, Nf = cubic_field(p)
    u = [log[(x, y, 0)] for (x, y) in W]
    assert len(set(u)) == t
    Dw = max(u)
    nbst = 10 * t
    if family == 'partial':
        v = []
    elif family == 'rand':
        rng = random.Random(530 * 10 ** 4 + p)
        v = rng.sample(range(Dw + 1, 2 * Dw + 2), nbst)
    elif family == 'ruler':
        v = [Dw + 1 + r for r in ruler(nbst)]
    elif family == 'band':          # booster of wheel b, edge e: base u_b + Omega * r_{e+1}, r = ruler(11) (Sidon, r_0 = 0)
        Om = 2 * Dw + 1; r = ruler(11); assert r[0] == 0 and sidon_incl_doubles(r)
        v = [u[b] + Om * r[e + 1] for b in range(t) for e in range(10)]
    else:
        raise ValueError(family)
    Kfull = 2 * (Q * max(u + v) + span + 1) + 1    # helper offset fixed by the full layout (kept under deletion)
    keep = range(t) if keep is None else sorted(keep)
    blocks = []                      # (kind, owner wheel, columns, base)
    for b in keep: blocks.append(('w', b, S[b], u[b]))
    for b in (keep if v else []):
        for e, (k, l) in enumerate(EDGES):
            blocks.append(('b', b, (S[b][k], S[b][l]), v[10 * b + e]))
    site = {}
    for bi, (kind, own, cols, base) in enumerate(blocks):
        for i in cols:
            x = Q * base + Dp[i] + 1
            assert x not in site; site[x] = bi
    core = sorted(site); cmax = core[-1]
    K = Kfull; assert K > 2 * cmax
    if family == 'partial':
        # T-1 full translates plus 5 partial ones: translate T-1+i holds the columns of slots i, i+1 (mod 5) and 5
        # (index c has slot c % 6), which contain every rim edge (i,i+1) and spokes (i,5),(i+1,5) but no diagonal.
        Z = ruler(T + 4)
        H = [K + Q * z + d + 1 for z in Z[:T - 1] for d in Dp]
        for i in range(5):
            H += [K + Q * Z[T - 1 + i] + Dp[c] + 1 for c in range(n) if c % 6 in (i, (i + 1) % 5, 5)]
    else:
        Z = ruler(T - 1)
        H = [K + Q * z + d + 1 for z in Z for d in Dp]
    assert sidon_incl_doubles(Z)
    assert len(set(H)) == len(H) and min(H) > 2 * cmax
    C = sorted(set(core) | set(H)); assert len(C) == len(core) + len(H)
    wheels = [[Q * u[b] + Dp[S[b][j]] + 1 for j in range(6)] for b in keep]
    # same-column wheel pairs whose base difference lies in (Z - Z) minus 0: the 'exact hits' (helper pair of gap Q dz)
    zd = {a - b for a in Z for b in Z if a != b}
    col = defaultdict(list)
    for b in keep:
        for i in S[b]: col[i].append(b)
    hits = [(A, Cw) for c in col.values() for A, Cw in itertools.combinations(c, 2) if u[A] - u[Cw] in zd]
    return dict(n=n, t=t, keep=list(keep), hits=hits, nZ=len(Z), Q=Q, span=span, Dw=Dw, vmax=max(v, default=Dw), blocks=blocks, site=site, core=core, H=H, C=C,
                wheels=wheels, M=max(C), Mcore=cmax)


def run(p, L, table, family, keep=None):
    T1, T2, T3, T4, T5 = thresholds(L, table)
    t0 = time.time()
    B = build(p, T4, family, keep)
    C, site, blocks, wheels = B['C'], B['site'], B['blocks'], B['wheels']
    Qs = additive_quads(C)
    load = Counter(); vload = Counter()
    core = set(B['core'])
    stray_v = Counter(); nstray = 0; wonly = 0
    designed = 0
    for q in Qs:
        for pr in itertools.combinations(q, 2): load[pr] += 1
        for x in q: vload[x] += 1
        cs = [x for x in q if x in core]
        if len(cs) == 4:
            bl = [site[x] for x in q]
            kinds = Counter(bl)
            # designed: wheel edge + its booster (two blocks, two sites each, booster owned by the wheel)
            if len(kinds) == 2 and sorted(kinds.values()) == [2, 2]:
                b1, b2 = kinds
                o = {blocks[b1][1], blocks[b2][1]}
                if len(o) == 1 and {blocks[b1][0], blocks[b2][0]} == {'w', 'b'}:
                    designed += 1; continue
            nstray += 1
            for x in q: stray_v[x] += 1
            if all(blocks[b][0] == 'w' for b in bl): wonly += 1
    assert wonly == 0                                     # HEAVYDENSE3 Theorem: no wheel-only stray
    assert designed == (0 if family == 'partial' else 10 * B['t'])
    if family == 'partial': assert nstray == 0                 # core = wheels only: no core four-set at all
    elo = min(load[tuple(sorted((w[i], w[j])))] for w in wheels for i, j in EDGES)
    dlo = min(load[tuple(sorted((w[i], w[j])))] for w in wheels for i, j in DIAG)
    dhi = max(load[tuple(sorted((w[i], w[j])))] for w in wheels for i, j in DIAG)
    assert elo >= T4 and dlo >= T4 - 1
    if family == 'partial': assert dhi == T4 - 1
    wsites = [x for w in wheels for x in w]
    maxs = max((stray_v[x] for x in wsites), default=0)
    maxcv = max(vload[x] for x in core)
    print(f"p={p} n={B['n']} t={B['t']} kept={len(B['keep'])} family={family} {table} L={L} T4={T4} T5={T5}: |C|={len(C)} "
          f"(core {len(core)}, helpers {len(B['H'])}) M={B['M']} Delta_w={B['Dw']} max booster base={B['vmax']} "
          f"four-sets={len(Qs)} designed core={designed} core strays={nstray} max wheel-site stray load={maxs} "
          f"max core vertex load={maxcv} edge load min={elo} diagonal load {dlo}..{dhi}", flush=True)
    U, adj, F, E, org, steps, nq = refine(C, [], L, table=table)
    assert nq == len(Qs) and not F
    Us = set(U)
    live = sum(all(x in Us for x in w) for w in wheels)
    good = 0; why = Counter(); leave = Counter()
    for w in wheels:
        ws = set(w)
        if not ws <= Us: why['site removed'] += 1; continue
        want = {frozenset((w[i], w[j])) for i, j in EDGES}
        inside = {frozenset((a, b)) for a in w for b in adj[a] if b in ws}
        out = any(b not in ws for a in w for b in adj[a])
        if inside != want: why['diagonal edge' if inside > want else 'edge missing' if inside < want else 'other'] += 1
        elif out:
            why['edge leaves'] += 1
            for a in w:
                for b in adj[a]:
                    if b in ws: continue
                    if b not in site: leave['to helper'] += 1
                    else:
                        o = blocks[site[b]]
                        same = (b - a) % B['Q'] == 0
                        leave[f"to {'wheel' if o[0] == 'w' else 'booster'}{' same column' if same else ''}"] += 1
        else: good += 1
    tags = Counter(o if isinstance(o, str) else o[0] for o in org.values())
    m = B['M'] ** 0.5
    print(f"  stage: {steps} steps, |U|={len(U)}, {len(E)} edges {dict(tags)}; wheels with all sites live {live}/{B['t']}, "
          f"isolated induced W5 {good}/{B['t']}; failures {dict(sorted(why.items()))}, leaving edges {dict(sorted(leave.items()))}; "
          f"t/m^(4/5)={B['t'] / m ** 0.8:.5f}", flush=True)
    print(f"  [{time.time() - t0:.1f}s]", file=sys.stderr, flush=True)
    if keep is not None:
        assert good == len(B['keep'])                     # every kept wheel is an isolated induced W5
    bad = {b for pr in B['hits'] for b in pr}
    nhit = len(bad)
    bad |= {B['keep'][k] for k, w in enumerate(wheels) if any(vload[x] >= T5 for x in w)}
    print(f"  exact hits (same-column wheel pairs with base difference in Z-Z): {len(B['hits'])} "
          f"(<= |Z|(|Z|-1)/2 = {B['nZ'] * (B['nZ'] - 1) // 2}), wheels in them {nhit}; "
          f"wheels to delete (hits or a site of load >= T5) {len(bad)}", flush=True)
    assert len(B['hits']) <= B['nZ'] * (B['nZ'] - 1) // 2
    return good, bad


if __name__ == '__main__':
    p, L, table = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    for fam in sys.argv[5:]:
        good, bad = run(p, L, table, fam)
        if fam == 'partial':
            keep = set(range(p * (p - 1) // 6)) - bad
            good2, _ = run(p, L, table, fam, keep)
            print(f"  after monotone deletion of {len(bad)} wheels: {good2}/{len(keep)} kept wheels are isolated "
                  f"induced W5 (asserted)", flush=True)
