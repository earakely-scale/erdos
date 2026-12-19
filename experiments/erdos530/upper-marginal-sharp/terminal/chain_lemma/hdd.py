"""Copy of reach2_close/hdd.py from t-e0d3fbef77 (pending review when this was written), path setup made relative.
Exact vertex enumeration (double description, integer rays, combinatorial adjacency) of the clique + odd-hole
polytope of a graph. Stdlib only. Usage: python3 -B hdd.py open_graphs.json IDX"""
import sys, json, time
from math import gcd
from pathlib import Path
from fractions import Fraction
T = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(T), str(T.parents[1]/"terminal-census")]
import census

def rows_of(sites, edges):
    A = sorted(sites)
    adj = {v: set() for v in A}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    S = census.sub(A, adj)
    st, H, an = census.atom_status(set(A), S)
    idx = {v: k for k, v in enumerate(A)}
    R = [([idx[v] for v in sorted(K)], 1, 1) for K in census.max_cliques(A, S) if len(K) >= 2]
    R += [([idx[v] for v in sorted(h)], 2, len(h) - 1) for h in H]   # coef*sum x <= rhs*lambda
    return A, adj, R, len(H)

def dd(n, R, log=print):
    d = n + 1
    # constraint list: as (vector a) meaning a.(x,lam) <= 0
    cons = [tuple(-1 if j == i else 0 for j in range(d)) for i in range(d)]  # -x_i<=0, -lam<=0
    rays = [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
    zs = [ (((1 << d) - 1) & ~(1 << i)) for i in range(d)]     # zero-set bitmask over constraints
    # order rows: BFS-ish by min index
    R = sorted(R, key=lambda r: (max(r[0]), r[1], len(r[0]), r[0]))
    for (S, c, rhs) in R:
        a = [0] * d
        for j in S: a[j] = c
        a[n] = -rhs
        k = len(cons); cons.append(tuple(a))
        vals = [sum(ai * ri for ai, ri in zip(a, r)) for r in rays]
        pos = [i for i, v in enumerate(vals) if v > 0]
        neg = [i for i, v in enumerate(vals) if v < 0]
        zer = [i for i, v in enumerate(vals) if v == 0]
        # bitmask of rays zero on each constraint (over current rays)
        M = len(rays)
        onc = [0] * k
        for i, z in enumerate(zs):
            zz = z
            while zz:
                lb = zz & -zz; c_ = lb.bit_length() - 1; onc[c_] |= 1 << i; zz ^= lb
        new_r, new_z = [], []
        need = d - 2
        # bit-sliced counters over the neg rays: for each p, count of p's zero constraints each q shares
        nb = len(neg)
        oncn = [0] * k
        for j, q in enumerate(neg):
            zz = zs[q]
            while zz:
                lb = zz & -zz; oncn[lb.bit_length() - 1] |= 1 << j; zz ^= lb
        nbits = max(1, need.bit_length() + 1)
        for p in pos:
            Zp = zs[p]
            if Zp.bit_count() < need: continue
            planes = [0] * (k.bit_length() + 1)
            zz = Zp
            while zz:
                lb = zz & -zz; carry = oncn[lb.bit_length() - 1]; zz ^= lb
                i = 0
                while carry:
                    c = planes[i]; planes[i] = c ^ carry; carry &= c; i += 1
            allm = (1 << nb) - 1
            gt, eq = 0, allm
            for i in range(len(planes) - 1, -1, -1):
                if (need >> i) & 1: eq &= planes[i]
                else: gt |= eq & planes[i]; eq &= ~planes[i]
            cand = (gt | eq) & allm
            while cand:
                lb = cand & -cand; j = lb.bit_length() - 1; cand ^= lb
                q = neg[j]
                Z = Zp & zs[q]
                common = (1 << M) - 1
                zz = Z
                while zz:
                    lb2 = zz & -zz; common &= onc[lb2.bit_length() - 1]; zz ^= lb2
                    if common == (1 << p) | (1 << q): break
                if common != (1 << p) | (1 << q): continue
                vp, vq = vals[p], -vals[q]
                r = tuple(vq * x + vp * y for x, y in zip(rays[p], rays[q]))
                g = 0
                for x in r: g = gcd(g, x)
                r = tuple(x // g for x in r)
                new_r.append(r); new_z.append(Z | (1 << k))
        keep = neg + zer
        rays = [rays[i] for i in keep] + new_r
        zs = [zs[i] | ((1 << k) if vals[i] == 0 else 0) for i in keep] + new_z
        log(f"  row {k - d}/{len(R)} size {len(S)}: rays {len(rays)}")
    return rays

if __name__ == "__main__":
    G = json.load(open(sys.argv[1]))[int(sys.argv[2])]
    t0 = time.process_time()
    A, adj, R, nh = rows_of(G["sites"], G["edges"])
    print(f"graph n={len(A)} m={len(G['edges'])}: {len(R) - nh} clique rows, {nh} odd-hole rows", flush=True)
    rays = dd(len(A), R, log=lambda s: print(s, file=sys.stderr, flush=True))
    n = len(A)
    assert all(r[n] > 0 for r in rays), "unbounded?"
    verts = [tuple(Fraction(x, r[n]) for x in r[:n]) for r in rays]
    frac = [v for v in verts if any(x.denominator != 1 for x in v)]
    # sanity: integral vertices = stable sets, all of them
    print(f"vertices {len(verts)}, fractional {len(frac)}")
    if not frac:
        # cross-check: number of stable sets
        ns = 0
        def cnt(rem):
            if not rem: return 1
            v = rem[0]; return cnt(rem[1:]) + cnt([u for u in rem[1:] if u not in adj[v]])
        ns = cnt(list(A))
        print(f"stable sets {ns}; equal: {ns == len(verts)}")
        print("-> h-perfect: complete vertex enumeration, all vertices integral [exact computation]")
    else:
        v = frac[0]
        print("fractional vertex:", [str(x) for x in v])
    print(f"time {time.process_time() - t0:.1f}s", file=sys.stderr)
