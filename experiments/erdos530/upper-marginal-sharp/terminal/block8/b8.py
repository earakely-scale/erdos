"""Block 8 (and 9, 10) of the reach2 job 10/6/final, split into checkpointed sub-blocks.

Measured (measure.log): in block 8 the second reduction takes ~40 s and the final refinement refine(C2, ., 5, final)
~18 s at 1.6 GB. What never finished is census.hperfect_report's odd_antiholes(U, adj, 7) on the final graph: its pool
(degree >= 4) has 108 vertices, so it walks C(108, 7) = 2.8e10 subsets, and reach2.job calls it a second time when the
verdict is not 'h-perfect'. This driver runs reach2_fast's `part` unchanged except that census.odd_antiholes is replaced
by fast_anti.odd_antiholes_conn (same list, same order; `python3 -B fast_anti.py` tests it), exactly as reach2_fast
replaces census.alpha_w. Accepted files are imported, not edited.

Usage (from this directory):
  python3 -B b8.py part ROW L1 TABLE K     -> parts/ROW_L1_TABLE.K.out (the checkpoint: reach2.job's block K stdout,
                                              byte-identical by construction); timing and RSS to stderr
  python3 -B b8.py refined ROW L1 TABLE K  -> parts/ROW_L1_TABLE.K.refined.json, the within-block resume point (K >= 1):
                                              second reduction + final refinement of block K (reach2.job's
                                              traced_refine calls), saved as deterministic tagged JSON
  python3 -B b8.py resume ROW L1 TABLE K   -> block K's stdout rebuilt from that JSON alone (census report, S1 point,
                                              NONHP records: reach2.job lines 186-206 verbatim), asserted equal to
                                              parts/ROW_L1_TABLE.K.out when that exists
  python3 -B b8.py combine ROW L1 TABLE    -> joins blocks 0..10 into parts/ROW_L1_TABLE.log, asserting the end line,
                                              and compares every block that ../reach2_runs/parts/ also has (stamped)
"""
import hashlib, json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent), str(HERE.parents[2] / "terminal-census")]
import reach2_fast                     # installs alpha_w_fast
import census, reach2, fast_anti
census.odd_antiholes = fast_anti.odd_antiholes_conn
PARTS = HERE / "parts"


def part(r, l, t, k):
    PARTS.mkdir(exist_ok=True)
    out = PARTS / f"{r}_{l}_{t}.{k}.out"
    tmp = out.with_suffix(".tmp")
    with open(tmp, "w") as f:
        so, sys.stdout = sys.stdout, f
        try:
            reach2.job(r, l, t, part=k)
        finally:
            sys.stdout = so
    tmp.rename(out)


def enc(x):
    """deterministic tagged JSON for the refine output (sets, tuples, int-keyed dicts)"""
    if isinstance(x, (set, frozenset)):
        return {"set" if isinstance(x, set) else "fset": sorted((enc(y) for y in x), key=json.dumps)}
    if isinstance(x, tuple): return {"tup": [enc(y) for y in x]}
    if isinstance(x, list): return [enc(y) for y in x]
    if isinstance(x, dict): return {"dict": sorted(([enc(k), enc(v)] for k, v in x.items()), key=json.dumps)}
    assert x is None or isinstance(x, (int, str, bool)), type(x)
    return x


def dec(x):
    if isinstance(x, list): return [dec(y) for y in x]
    if isinstance(x, dict):
        (t, v), = x.items()
        if t == "set": return {dec(y) for y in v}
        if t == "fset": return frozenset(dec(y) for y in v)
        if t == "tup": return tuple(dec(y) for y in v)
        return {dec(k): dec(w) for k, w in v}
    return x


def _ctx(r):
    S = reach2.setup(quiet=True)
    return S, S['targets'][r], [reach2.Q * r + c for c in reach2.CORE]


def refined(r, l, t, k):
    """the within-block checkpoint: everything block K's census step needs, saved before the census runs"""
    import time
    PARTS.mkdir(exist_ok=True)
    t0 = time.process_time()
    S, tgt, core = _ctx(r)
    out, fate = reach2.traced_refine(S['C1'], tgt, l, t, set(core) | {reach2.Q * r + c for c in reach2.MARKS})
    C2 = sorted(set(out[2]) | out[0])
    L, t2 = [(L, t2) for L in reach2.LS for t2 in reach2.TABLES][k - 1]
    o2, f2 = reach2.traced_refine(C2, tgt, L, t2, set(core) & set(C2))
    rec = {"row": r, "L1": l, "table": t, "block": k, "L": L, "table2": t2, "C2": C2,
           "o2": enc(tuple(o2)), "f2": enc(f2)}
    p = PARTS / f"{r}_{l}_{t}.{k}.refined.json"
    p.write_text(json.dumps(rec, sort_keys=True, separators=(",", ":")))
    print(f"wrote {p.name} sha256 {hashlib.sha256(p.read_bytes()).hexdigest()} "
          f"({time.process_time() - t0:.1f}s)", file=sys.stderr)


def resume(r, l, t, k):
    import io
    rec = json.loads((PARTS / f"{r}_{l}_{t}.{k}.refined.json").read_text())
    S, tgt, core = _ctx(r)
    M, seed, P = S['M'], S['seeds'][r], reach2.P
    C2, L, t2, f2 = rec["C2"], rec["L"], rec["table2"], dec(rec["f2"])
    U, adj, F, E, _, st, nq2 = dec(rec["o2"])
    buf = io.StringIO()
    so, sys.stdout = sys.stdout, buf
    try:   # reach2.job lines 186-206, unchanged
        rep = census.hperfect_report(U, adj)
        live = [x for x, v in zip(reach2.CORE, core) if v in U]
        dead = [f"{x}:{f2[v][1]}@{f2[v][0]}" for x, v in zip(reach2.CORE, core) if v in C2 and v not in U and v not in F]
        print(f"  final L={L} {t2}: four-sets={nq2} queries={st - 1} |F|={len(F)} |U|={len(U)} |E|={len(E)} "
              f"core live={live} core deleted (r:rule@step)={dead} verdict={rep['certified']} "
              f"comps={rep['comps']} big={rep['bigcomp']} holes={rep['holes']} obstructions={rep['wheels_antiholes']} "
              f"atoms_open={rep['atoms_open']} delete={rep['delete_lb']}..{rep['delete_ub']}")
        if all(v in U for v in core):
            reach2.s1_point(core, adj, U, E, dict(M=M, p=P, row=r, seed=seed, target=tgt, L1=l, table1=t, L=L,
                                                  table2=t2))
        if rep['certified'] != 'h-perfect':
            hs = census.holes(U, adj, 13)
            odd = [h for h in hs if len(h) % 2 and len(h) >= 5]
            anti = [a for kk in (7, 9) for a in census.odd_antiholes(U, adj, kk)]
            for kind, X in census.obstructions(U, adj, odd, anti):
                comp = next(c for c in census.components(U, adj) if X <= set(c))
                rec2 = dict(M=M, p=P, row=r, seed=seed, target=tgt, L1=l, table1=t, L=L, table2=t2,
                            kind=kind, obstruction=sorted(X), component=sorted(comp),
                            edges=sorted(sorted(e) for e in E if set(e) <= set(comp)))
                print("  NONHP " + json.dumps(rec2, separators=(',', ':')))
        if k == len(reach2.LS) * len(reach2.TABLES):
            print(f"end row={r} L1={l} table={t}", flush=True)
    finally:
        sys.stdout = so
    text = buf.getvalue()
    out = PARTS / f"{r}_{l}_{t}.{k}.out"
    if out.exists():
        assert out.read_text() == text, "resumed output differs from the block checkpoint"
        print(f"resume {r} {l} {t} {k}: identical to {out.name} (sha256 {hashlib.sha256(text.encode()).hexdigest()})")
    else:
        sys.stdout.write(text)


def combine(r, l, t):
    acc = HERE.parent / "reach2_runs" / "parts"
    stamp = reach2_fast.stamp(r, l, t)
    blocks = [(PARTS / f"{r}_{l}_{t}.{k}.out").read_text() for k in range(11)]
    for k, b in enumerate(blocks):
        a, s = acc / f"{r}_{l}_{t}.{k}.out", acc / f"{r}_{l}_{t}.{k}.stamp"
        if a.exists() and s.exists() and s.read_text().strip() == stamp:
            assert a.read_text() == b, f"block {k} differs from the accepted reach2_runs block"
            print(f"block {k}: identical to accepted ../reach2_runs/parts/{a.name}")
        else:
            print(f"block {k}: new (no accepted block)")
    text = "".join(blocks)
    assert text.splitlines()[-1] == f"end row={r} L1={l} table={t}", "joined log lacks its end line"
    (PARTS / f"{r}_{l}_{t}.log").write_text(text)
    print(f"joined {r}_{l}_{t}.log sha256 {hashlib.sha256(text.encode()).hexdigest()}")


if __name__ == "__main__":
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == "part":
        part(int(a[0]), int(a[1]), a[2], int(a[3]))
    elif cmd in ("refined", "resume"):
        globals()[cmd](int(a[0]), int(a[1]), a[2], int(a[3]))
    elif cmd == "combine":
        combine(int(a[0]), int(a[1]), a[2])
    else:
        sys.exit(__doc__)
