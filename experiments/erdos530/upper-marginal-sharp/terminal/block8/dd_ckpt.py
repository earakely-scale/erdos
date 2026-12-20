"""Resumable double description for ../reach2_close/hdd.py: the same algorithm, the same row order, the same
arithmetic, but the state after every row (rays and their zero-set bitmasks) can be saved and resumed, so a DD
that needs several CPU-hours runs as a sequence of bounded commands.  hdd.py is imported (rows_of), not edited;
its dd() loop body is restated in step() below line for line (hdd.dd has no resume point).
Usage: python3 -B dd_ckpt.py ATOMS.json IDX CKPT.json.gz BUDGET
  BUDGET = wall seconds, or PN = deterministic: finish/continue the current row for at most N positive rays, stop
  (a reviewer rerun of a PN sub-block from the same input checkpoint gives a byte-identical checkpoint)
  - starts from CKPT if it exists (asserting it belongs to this graph), runs rows until BUDGET CPU-seconds have
    passed, stopping inside a row (between two positive rays) if needed, then writes CKPT (gzip, mtime 0, sorted JSON: byte-deterministic);
  - when every row is done it prints the vertex count, the fractional count and, if all are integral, the stable-set
    count and the h-perfect verdict exactly as hdd.py does."""
import sys, json, gzip, time, hashlib
from math import gcd
from fractions import Fraction
from pathlib import Path
HERE = Path(__file__).resolve().parent
WALL_CAP = 660   # PN also stops (and saves) after this many wall seconds, so a loaded host can't push a command past
                 # 15 min; the "partial: X positive rays done" line then tells a reviewer which P reproduces it
sys.path.insert(0, str(HERE.parent / "reach2_close"))
import hdd


def step(n, k, rays, zs, row, part=None, deadline=None, maxpos=None):
    """hdd.dd's loop body for one row; k = index of the new constraint (d + rows done).
    Within-row resume: part = (next index into pos, new_r, new_z) continues a row that an earlier command
    stopped; if time.monotonic() passes deadline (wall) between two positive rays, returns ("partial", (pi, new_r, new_z))
    instead.  The pos loop appends in pos order, so a row done in pieces gives the identical lists."""
    d = n + 1
    S, c, rhs = row
    a = [0] * d
    for j in S: a[j] = c
    a[n] = -rhs
    vals = [sum(ai * ri for ai, ri in zip(a, r)) for r in rays]
    pos = [i for i, v in enumerate(vals) if v > 0]
    neg = [i for i, v in enumerate(vals) if v < 0]
    zer = [i for i, v in enumerate(vals) if v == 0]
    M = len(rays)
    onc = [0] * k
    for i, z in enumerate(zs):
        zz = z
        while zz:
            lb = zz & -zz; c_ = lb.bit_length() - 1; onc[c_] |= 1 << i; zz ^= lb
    pi0, new_r, new_z = part if part else (0, [], [])
    need = d - 2
    nb = len(neg)
    oncn = [0] * k
    for j, q in enumerate(neg):
        zz = zs[q]
        while zz:
            lb = zz & -zz; oncn[lb.bit_length() - 1] |= 1 << j; zz ^= lb
    for pi in range(pi0, len(pos)):
        if pi > pi0 and ((deadline is not None and time.monotonic() >= deadline)
                         or (maxpos is not None and pi - pi0 >= maxpos)):
            print(f"    row stats: {len(pos)} positive, {len(neg)} negative, {len(zer)} zero rays", flush=True)
            return "partial", (pi, new_r, new_z)
        p = pos[pi]
        Zp = zs[p]
        if Zp.bit_count() < need: continue
        planes = [0] * (k.bit_length() + 1)
        zz = Zp
        while zz:
            lb = zz & -zz; carry = oncn[lb.bit_length() - 1]; zz ^= lb
            i = 0
            while carry:
                c0 = planes[i]; planes[i] = c0 ^ carry; carry &= c0; i += 1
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
    return rays, zs, len(pos) - pi0


def main(path, idx, ck, budget):
    G = json.load(open(path))[idx]
    gid = hashlib.sha256(json.dumps([sorted(G["sites"]), sorted(map(sorted, G["edges"]))]).encode()).hexdigest()
    A, adj, R, nh = hdd.rows_of(G["sites"], G["edges"])
    n = len(A); d = n + 1
    R = sorted(R, key=lambda r: (max(r[0]), r[1], len(r[0]), r[0]))   # hdd.dd's row order
    ck = Path(ck)
    if ck.exists():
        st = json.loads(gzip.decompress(ck.read_bytes()))
        assert st["graph"] == gid, "checkpoint is for another graph"
        done, rays, zs = st["done"], [tuple(r) for r in st["rays"]], [int(z, 16) for z in st["zs"]]
        part = st.get("part")
        if part: part = (part[0], [tuple(r) for r in part[1]], [int(z, 16) for z in part[2]])
    else:
        done, part = 0, None
        rays = [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
        zs = [(((1 << d) - 1) & ~(1 << i)) for i in range(d)]
    print(f"graph n={n} m={len(G['edges'])}: {len(R) - nh} clique rows, {nh} odd-hole rows; start at row {done}",
          flush=True)
    t0 = time.process_time(); w0 = time.monotonic()
    left = int(budget[1:]) if budget.startswith("P") else None
    while done < len(R):
        t1 = time.process_time()
        if budget.startswith("P"):            # deterministic: N positive rays in total (across rows), then stop
            out = step(n, d + done, rays, zs, R[done], part, w0 + WALL_CAP, left)
        else:
            out = step(n, d + done, rays, zs, R[done], part, w0 + float(budget))
        if out[0] == "partial":
            part = out[1]
            print(f"  row {done}/{len(R)} partial: {part[0]} positive rays done, {len(part[1])} new rays "
                  f"({time.process_time() - t1:.1f}s)", flush=True)
            break
        rays, zs, used = out; part = None
        done += 1
        print(f"  row {done - 1}/{len(R)} size {len(R[done - 1][0])}: rays {len(rays)} "
              f"({time.process_time() - t1:.1f}s)", flush=True)
        if budget.startswith("P"):
            left -= used
            if left <= 0: break
            if time.monotonic() - w0 >= WALL_CAP: break
        elif time.monotonic() - w0 >= float(budget): break
    st = {"graph": gid, "done": done, "rays": [list(r) for r in rays], "zs": [format(z, "x") for z in zs]}
    if part: st["part"] = [part[0], [list(r) for r in part[1]], [format(z, "x") for z in part[2]]]
    tmp = ck.with_suffix(".tmp")
    tmp.write_bytes(gzip.compress(json.dumps(st, separators=(",", ":")).encode(), mtime=0))
    tmp.replace(ck)
    print(f"checkpoint {ck.name}: rows done {done}/{len(R)}, rays {len(rays)}, "
          f"sha256 {hashlib.sha256(ck.read_bytes()).hexdigest()}, {time.process_time() - t0:.1f}s", flush=True)
    if done < len(R) or part: return
    assert all(r[n] > 0 for r in rays), "unbounded?"
    verts = [tuple(Fraction(x, r[n]) for x in r[:n]) for r in rays]
    frac = [v for v in verts if any(x.denominator != 1 for x in v)]
    print(f"vertices {len(verts)}, fractional {len(frac)}")
    if frac:
        print("fractional vertex:", [str(x) for x in frac[0]])
        return
    nbm = {v: 0 for v in A}; ix = {v: i for i, v in enumerate(A)}
    for v in A:
        for u in adj[v]: nbm[v] |= 1 << ix[u]
    from functools import lru_cache
    @lru_cache(None)
    def cnt(m):
        if not m: return 1
        i = (m & -m).bit_length() - 1
        return cnt(m & ~(1 << i)) + cnt(m & ~(1 << i) & ~nbm[A[i]])
    ns = cnt((1 << n) - 1)
    print(f"stable sets {ns}; equal: {ns == len(verts)}")
    if ns == len(verts):
        print("-> h-perfect: complete vertex enumeration, all vertices integral [exact computation]")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4])
