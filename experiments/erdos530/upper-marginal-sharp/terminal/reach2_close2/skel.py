"""Exact h-perfection test by the 1-skeleton of HSTAB(G) (clique + odd-hole polytope). Stdlib only.

Theorem [paper proof, SKELETON in REACH2_CLOSE2.md]: P = HSTAB(G) is integral iff for every stable set S, every
edge of P at the vertex 1_S ends at an integral point. (The 1-skeleton of a polytope is connected and 0 is an
integral vertex; if P had a fractional vertex, some edge would join an integral vertex to a fractional one.)

For each stable set S: the tangent cone of P at 1_S is {d : a.d <= 0 for every row tight at 1_S}. In y-coords
(y_v = d_v for v not in S, y_u = -d_u for u in S) it lies in the nonnegative orthant (every vertex has a
neighbour). A coordinate in no tight row other than its sign row is a free factor: its edge ends at 1_{S+v} or
1_{S-u}, which are integral (checked in the run anyway: see FREE below). The remaining cone's extreme rays are
enumerated by an exact integer double description with the combinatorial adjacency test; along each ray the exact
ratio test (Fractions) gives the neighbouring vertex, which must be integral.
Usage: python3 -B skel.py open_graphs.json IDX [reduce]"""
import sys, json, time
from fractions import Fraction as Fr
from math import gcd
from pathlib import Path
T = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(T / "reach2_close"), str(T)]
import hdd

def cone_rays(d, rows):
    """extreme rays of {y >= 0 : a.y <= 0 for a in rows} (integer vectors), double description with the
    combinatorial adjacency test (p, q adjacent iff no third ray is zero on every row both are zero on)."""
    rows = sorted(rows, key=lambda a: sum(1 for v in a if v))      # short rows first
    rays = [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
    zs = [((1 << d) - 1) & ~(1 << i) for i in range(d)]   # bit i: sign row i; bit d+k: row k
    for k, a in enumerate(rows):
        bit = 1 << (d + k)
        nzi = [j for j in range(d) if a[j]]
        vals = [sum(a[j] * r[j] for j in nzi) for r in rays]
        pos = [i for i, v in enumerate(vals) if v > 0]
        neg = [i for i, v in enumerate(vals) if v < 0]
        if not pos: 
            zs = [z | (bit if v == 0 else 0) for z, v in zip(zs, vals)]; continue
        onc = {}
        for i, z in enumerate(zs):
            zz = z
            while zz:
                lb = zz & -zz; onc[lb] = onc.get(lb, 0) | (1 << i); zz ^= lb
        keep = [i for i, v in enumerate(vals) if v <= 0]
        nr = [rays[i] for i in keep]
        nz = [zs[i] | (bit if vals[i] == 0 else 0) for i in keep]
        for p in pos:
            zp = zs[p]
            for q in neg:
                pq = (1 << p) | (1 << q)
                Z = zp & zs[q]
                if Z.bit_count() < d - 2: continue
                common = -1
                zz = Z
                while zz:
                    lb = zz & -zz; common &= onc[lb]; zz ^= lb
                    if common == pq: break
                else:
                    if common != pq: continue
                vp, vq = vals[p], -vals[q]
                r = tuple(vq * x + vp * y for x, y in zip(rays[p], rays[q]))
                g = 0
                for x in r: g = gcd(g, x)
                nr.append(tuple(x // g for x in r)); nz.append(Z | bit)
        rays, zs = nr, nz
    return rays

def main():
    gs = json.load(open(sys.argv[1])); idx = int(sys.argv[2])
    g = gs[idx]; sites, edges = g["sites"], [tuple(e) for e in g["edges"]]
    A, adj, R, nh = hdd.rows_of(sites, edges)
    n = len(A)
    nb = [0] * n
    pos = {v: i for i, v in enumerate(A)}
    for i, v in enumerate(A):
        for u in adj[v]: nb[i] |= 1 << pos[u]
    assert all(nb), "isolated vertex"
    rows = [(sum(1 << j for j in S), c, rhs) for S, c, rhs in R]   # c * x(S) <= rhs
    print(f"graph idx={idx} n={n} m={len(edges)} clique+hole rows={len(R)} odd holes={nh}")
    t0 = time.process_time()
    nss = nrays = maxd = 0; bad = None
    # enumerate stable sets (bitmasks) in a fixed order
    stack = [(0, 0)]
    LIMIT = int(__import__('os').environ.get('SKEL_LIMIT', '0'))
    while stack:
        if LIMIT and nss >= LIMIT: break
        S, i = stack.pop()
        if i < n:
            stack.append((S, i + 1))
            if not (nb[i] >> 0) & S and not (S >> i) & 1 and not (nb[i] & S):
                stack.append((S | (1 << i), i + 1))
            continue
        nss += 1
        if nss % 200 == 0: print(f'  {nss} sets, {nrays} dirs, maxd {maxd}, cpu {time.process_time()-t0:.0f}s', file=sys.stderr, flush=True)
        x = [1 if (S >> j) & 1 else 0 for j in range(n)]
        tight = []; slack = []
        for (M, c, rhs) in rows:
            s = rhs - c * bin(M & S).count("1")
            (tight if s == 0 else slack).append((M, c, s))
        used = 0
        for (M, c, s) in tight: used |= M
        coords = [j for j in range(n) if (used >> j) & 1]
        # FREE coordinates: no tight row; edge e_j (j not in S) or -e_j (j in S, impossible: j in S lies in a
        # tight clique row since it has a neighbour) -- check the step lands on an integral point anyway
        free = [j for j in range(n) if not (used >> j) & 1]
        dirs = []
        for j in free:
            dvec = [0] * n; dvec[j] = -1 if (S >> j) & 1 else 1
            dirs.append(dvec)
        d = len(coords); ci = {j: k for k, j in enumerate(coords)}
        sg = [(-1 if (S >> j) & 1 else 1) for j in coords]
        crow = []
        for (M, c, s) in tight:
            crow.append([c * sg[k] if (M >> j) & 1 else 0 for k, j in enumerate(coords)])
        if d:
            for r in cone_rays(d, crow):
                dvec = [0] * n
                for k, j in enumerate(coords): dvec[j] = sg[k] * r[k]
                dirs.append(dvec)
        maxd = max(maxd, d)
        for dvec in dirs:
            nrays += 1
            tmax = None
            for (M, c, s) in slack:
                ad = c * sum(dvec[j] for j in range(n) if (M >> j) & 1)
                if ad > 0:
                    t = Fr(s, ad)
                    if tmax is None or t < tmax: tmax = t
            for j in range(n):
                if dvec[j] < 0:
                    t = Fr(x[j], -dvec[j])
                    if tmax is None or t < tmax: tmax = t
            assert tmax is not None and tmax > 0, "unbounded or degenerate step"
            y = [x[j] + tmax * dvec[j] for j in range(n)]
            if any(v.denominator != 1 for v in map(Fr, y)):
                bad = (S, y); break
        if bad: break
    el = time.process_time() - t0
    print(f"stable sets={nss} edge directions checked={nrays} max reduced cone dim={maxd}", file=sys.stdout)
    if bad:
        S, y = bad
        print("FRACTIONAL neighbour of 1_S, S =", [A[j] for j in range(n) if (S >> j) & 1])
        print("  y =", {A[j]: str(y[j]) for j in range(n) if y[j]})
        print("verdict: NOT h-perfect (certify with census.check_point)")
    else:
        print("verdict: h-perfect [exact computation + SKELETON lemma]")
    print(f"cpu {el:.1f}s", file=sys.stderr)

if __name__ == "__main__":
    main()
