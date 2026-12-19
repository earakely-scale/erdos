"""Exact replays for REACH2.md (t-92808c1a12): a planted S1 through the second and final reductions.

Construction (REACH.md "What survives the first reduction", scaled): modulus q=25 with REACH's labelling (core residues
CORE, marks PAIRS, seed residue 7), seed class {25 j + 7 : j in B} for the Bose-Chowla set B of p=5 (h=5, N=24, M=600).
The genuine first reduction (chain.first_reduction, T drawn by Random(0)) gives C1 and the common rows R. For each row j
of R the four marks 25 j + {4,6,12,16} join the target, a seed drawing the same T is found, and the first transcript is
asserted unchanged. Then reach_fastrefine.refine runs the second reduction at L1 in {3,4,5,6} under both tables, and the
final refinement on C2 at L in {2,...,6} under both tables, each final graph going through census.hperfect_report.

The fate of each planted site (rule and query step) is read with sys.monitoring at the start of the imported refine's
inner `remove`, from the caller frames; refine itself is not modified (FATE_CHECK compares outputs with tracing off).

Usage: python3 -B reach2.py controls | setup | job ROW L1 TABLE | part ROW L1 TABLE K   (logs are deterministic;
timings go to stderr; part K = block K of job, K = 0..10, see job)
"""
import inspect, itertools, json, sys, types
from fractions import Fraction
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
import census
import reach
from chain import first_reduction
from reach_fastrefine import refine
from sidon import bose_chowla, is_sidon
if not __debug__: raise RuntimeError("run with assertions enabled")

Q, S0, P = 25, 7, 5
CORE = (25, 21, 1, 5, 11, 13, 17, 3, 9)
PAIRS = ((4, 6), (12, 16))
MARKS = tuple(v for pr in PAIRS for v in pr)
L1S, TABLES, LS = (3, 4, 5, 6), ("ordinary", "final"), (2, 3, 4, 5, 6)

# ---- fate tracing -------------------------------------------------------------------------------------------------
CODES = {c.co_name: c for c in refine.__code__.co_consts if isinstance(c, types.CodeType)}
_src, _start = inspect.getsourcelines(refine)
BRANCH = [(_start + i, int(s.strip()[5])) for i, s in enumerate(_src) if s.strip() in {f"if el{k}:" for k in range(1, 6)}]
assert [k for _, k in BRANCH] == [1, 2, 3, 4, 5]
TOOL = 4


def traced_refine(C, I, L, table, watch):
    """refine(C, I, L, table=table) plus fate[v] = (step, rule, how) for the first removal of each watched v."""
    fate = {}

    def on_start(code, offset):
        fr = sys._getframe(1)
        v = fr.f_locals['v']
        if v not in watch or v in fate:
            return
        caller = fr.f_back
        recorded = caller.f_code is CODES['record']
        outer = caller.f_back if recorded else caller
        assert outer.f_code is refine.__code__
        rule = max(k for ln, k in BRANCH if ln <= outer.f_lineno)
        loc = outer.f_locals
        if recorded:
            how = 'recorded (Yes)'
        elif rule in (1, 3, 5) and loc['v'] == v:
            how = 'queried, No'
        elif rule == 1:
            how = f"neighbour of recorded {loc['v']}"
        elif rule == 2:
            how = f"third of recorded pair {loc['P']}"
        else:
            raise AssertionError(("unexpected removal", rule, v))
        fate[v] = (loc['steps'], rule, how)

    mon = sys.monitoring
    mon.use_tool_id(TOOL, "reach2")
    try:
        mon.register_callback(TOOL, mon.events.PY_START, on_start)
        mon.set_local_events(TOOL, CODES['remove'], mon.events.PY_START)
        out = refine(C, I, L, table=table)
    finally:
        mon.set_local_events(TOOL, CODES['remove'], 0)
        mon.register_callback(TOOL, mon.events.PY_START, None)
        mon.free_tool_id(TOOL)
    return out, fate


def describe(v, out, fate):
    U, F = out[0], out[2]
    if v in F:
        s, r, h = fate[v]
        return f"F (rule {r} step {s})"
    if v in U:
        return "U"
    s, r, h = fate[v]
    return f"deleted rule {r} step {s}: {h}"


def fate_check():
    """Tracing changes nothing: compare traced and plain refine on a small planted instance."""
    S = setup(quiet=True)
    j = S['R'][0]
    tgt = S['targets'][j]
    for L, table in ((2, "ordinary"), (3, "final")):
        c = [x for x in S['C1'] if x <= 200]
        a, _ = traced_refine(c, [x for x in tgt if x <= 200], L, table, set(c))
        assert a == refine(c, [x for x in tgt if x <= 200], L, table=table)
    print("fate tracing: traced refine output identical to plain refine on 2 truncated instances")


# ---- construction -------------------------------------------------------------------------------------------------
def setup(quiet=False):
    base, N = bose_chowla(P)
    M, h = Q * N, P
    J = sorted(Q * j + S0 for j in base)
    assert is_sidon(J) and len(J) == h and max(J) <= M
    C1, T, rec = first_reduction(M, J, h, Random(0))
    rem = set(C1) - set(T) - set(rec)
    need = sorted(set(CORE) | set(MARKS))
    R = [j for j in range(N) if all(Q * j + r in rem for r in need)]
    seeds, targets = {}, {}
    for j in R:
        tgt = sorted(J + [Q * j + r for r in MARKS])
        assert is_sidon(tgt)
        seed = next(s for s in range(10**6) if sorted(Random(s).sample(tgt, h)) == J)
        assert first_reduction(M, tgt, h, Random(seed)) == (C1, T, rec)
        seeds[j], targets[j] = seed, tgt
    if not quiet:
        print(f"setup: q={Q} seed residue={S0} p={P} h={h} N={N} M={M} J={J}")
        print(f"  first reduction (Random(0)): T={T} records={rec} |C1|={len(C1)}")
        print(f"  common rows R ({len(R)}): {R}")
        print("  per-row augmented-target seed (same T, records and remainder asserted): "
              + " ".join(f"{j}:{seeds[j]}" for j in R))
    return dict(M=M, h=h, J=J, C1=C1, T=T, rec=rec, R=R, seeds=seeds, targets=targets)


def s1_point(core, adj, U, E, inp):
    """All 9 core sites live: test REACH's S1 point (1/(2|fibre|) on each fibre of the C7 blow-up) on G[core] with
    census.check_point (exact: clique and odd-hole inequalities hold, x(core) > alpha). A pass certifies that the final
    graph is not h-perfect, whatever census.hperfect_report could decide."""
    point = {core[k]: Fraction(1, 2 * len(f)) for f in reach.FIBRES for k in f}
    ne = sum(b in adj[a] for a, b in itertools.combinations(core, 2))
    try:
        value, alpha = census.check_point(core, adj, point, dict.fromkeys(core, 1))
    except AssertionError:
        print(f"    S1 point on the live core ({ne} induced edges; S1 has 13): not certified")
        return
    comp = next(c for c in census.components(U, adj) if core[0] in c)
    assert set(core) <= set(comp)
    print(f"    S1 point on the live core ({ne} induced edges; S1 has 13): certified, x(core)={value} > alpha={alpha}; "
          f"component of {len(comp)} vertices")
    rec = dict(inp, kind='S1-point', obstruction=sorted(core), value=str(value), alpha=alpha, component=sorted(comp),
               edges=sorted(sorted(e) for e in E if set(e) <= set(comp)))
    print("  NONHP " + json.dumps(rec, separators=(',', ':')))


# ---- one sweep job ------------------------------------------------------------------------------------------------
def job(row, L1, table, part=None):
    """One sweep job. part=None prints everything; part=K prints only block K (0 = second reduction header,
    k = 1..10 = the k-th final (L, table) run; block 10 also prints the end line), so that the blocks of parts 0..10,
    concatenated, are byte-identical to the whole job's stdout and a slow job can be checkpointed block by block."""
    import resource, time
    show = lambda k: part is None or part == k
    S = setup(quiet=True)
    assert row in S['R'] and L1 in L1S and table in TABLES
    M, tgt, seed = S['M'], S['targets'][row], S['seeds'][row]
    core = [Q * row + r for r in CORE]
    marks = [Q * row + r for r in MARKS]
    watch = set(core) | set(marks)
    t0 = time.process_time()
    out, fate = traced_refine(S['C1'], tgt, L1, table, watch)
    U1, adj1, F1, E1, origin1, steps, nq = out
    C2 = sorted(set(F1) | U1)
    t1 = time.process_time()
    if show(0):
        print(f"job row={row} L1={L1} table={table}: M={M} seed={seed} target={tgt}")
        print(f"  second reduction: |C1|={len(S['C1'])} four-sets={nq} queries={steps - 1} |F1|={len(F1)} "
              f"|U1|={len(U1)} |E1|={len(E1)} |C2|={len(C2)} core in C2={sum(v in C2 for v in core)}/9 "
              f"marks recorded={sum(v in F1 for v in marks)}/4")
        for r, v in zip(CORE, core):
            print(f"    core r={r:2d} site {v}: {describe(v, out, fate)}")
        for r, v in zip(MARKS, marks):
            print(f"    mark r={r:2d} site {v}: {describe(v, out, fate)}")
        print(f"  C2={C2}")
    finals = [(L, t2) for L in LS for t2 in TABLES]
    for k, (L, t2) in enumerate(finals, 1):
        if not show(k):
            continue
        o2, f2 = traced_refine(C2, tgt, L, t2, set(core) & set(C2))
        U, adj, F, E, _, st, nq2 = o2
        rep = census.hperfect_report(U, adj)
        live = [r for r, v in zip(CORE, core) if v in U]
        dead = [f"{r}:{f2[v][1]}@{f2[v][0]}" for r, v in zip(CORE, core) if v in C2 and v not in U and v not in F]
        print(f"  final L={L} {t2}: four-sets={nq2} queries={st - 1} |F|={len(F)} |U|={len(U)} |E|={len(E)} "
              f"core live={live} core deleted (r:rule@step)={dead} verdict={rep['certified']} "
              f"comps={rep['comps']} big={rep['bigcomp']} holes={rep['holes']} obstructions={rep['wheels_antiholes']} "
              f"atoms_open={rep['atoms_open']} delete={rep['delete_lb']}..{rep['delete_ub']}")
        if all(v in U for v in core):
            s1_point(core, adj, U, E, dict(M=M, p=P, row=row, seed=seed, target=tgt, L1=L1, table1=table, L=L,
                                            table2=t2))
        if rep['certified'] != 'h-perfect':
            hs = census.holes(U, adj, 13)
            odd = [h for h in hs if len(h) % 2 and len(h) >= 5]
            anti = [a for k in (7, 9) for a in census.odd_antiholes(U, adj, k)]
            for kind, X in census.obstructions(U, adj, odd, anti):   # each certified by census.check_point
                comp = next(c for c in census.components(U, adj) if X <= set(c))
                rec = dict(M=M, p=P, row=row, seed=seed, target=tgt, L1=L1, table1=table, L=L, table2=t2,
                           kind=kind, obstruction=sorted(X), component=sorted(comp),
                           edges=sorted(sorted(e) for e in E if set(e) <= set(comp)))
                print("  NONHP " + json.dumps(rec, separators=(',', ':')))
    if show(len(finals)):
        print(f"end row={row} L1={L1} table={table}", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
    tag = "" if part is None else f" part={part}"
    print(f"time row={row} L1={L1} table={table}{tag}: second {t1 - t0:.1f}s, final {time.process_time() - t1:.1f}s, "
          f"maxrss {rss} MB", file=sys.stderr, flush=True)


# ---- controls -----------------------------------------------------------------------------------------------------
def controls():
    reach.plant_small()       # REACH M=128 row: 4/9 core sites retained at L1=2 (asserted inside)
    reach.residue_replay()    # REACH M=10,440 row: 2,174 queries, |C2|=110, one pair site kept (asserted inside)
    fate_check()


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "controls":
        controls()
    elif cmd == "setup":
        setup()
    elif cmd == "job":
        job(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    elif cmd == "part":
        k = int(sys.argv[5])
        assert 0 <= k <= len(LS) * len(TABLES)
        job(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], part=k)
    else:
        raise SystemExit(__doc__)
