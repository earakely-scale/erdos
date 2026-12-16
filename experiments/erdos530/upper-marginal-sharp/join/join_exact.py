#!/usr/bin/env python3
"""Run ../antihole/enum_fast.py, ../antihole/bern_fast.py or ../antihole/stab_check.py unchanged on a complete join,
by registering the join as a named graph of a stand-in `graphs` module (every other name is passed through to
../antihole/graphs.py).

  C5K2 = C5 v K2: vertices 0..4 the rim C5 (i ~ i+-1 mod 5), 5 and 6 the K2, every rim-K2 pair an edge.
         Symmetries: dihedral group of the rim x swap(5, 6) (20 elements).
         Inequality for bern_fast (the only non-clique facet, Theorem J): x(rim) + 2 x(5) + 2 x(6) <= 2.
  C5K3 = C5 v K3: vertices 0..4 the rim C5, 5, 6 and 7 the triangle K3, every rim-triangle pair an edge.
         Symmetries: dihedral group of the rim x S3 on {5, 6, 7} (60 elements).
         Inequality for bern_fast (the only non-clique facet, Theorem J): x(rim) + 2 (x(5) + x(6) + x(7)) <= 2.
  C5K4 = C5 v K4: vertices 0..4 the rim C5, 5..8 the clique. The 240 symmetries preserve the join facet
         x(rim) + 2 x(K4) <= 2.
  A7K1 = complement of C7, v K1: vertices 0..6 the antihole (i ~ j iff |i - j| mod 7 not in {1, 6}), 7 the hub,
         every antihole-hub pair an edge.  Symmetries: dihedral group of the antihole, hub fixed (14 elements).
         extra_ineqs (for stab_check, as for the wheels W<n>): the antihole rank x(0..6) <= 2 and, last (the one
         bern_fast checks; the only non-clique facet, Theorem J), the join facet x(0..6) + 2 x(7) <= 2.
  A7K2 = complement of C7, v K2: adjacent hubs 7 and 8. Its 28 symmetries also permit swapping the hubs.
         The join facet is x(0..6) + 2 (x(7) + x(8)) <= 2.

Usage:  python3 join_exact.py enum C5K2|C5K3|C5K4|A7K1|A7K2 OUT.json [enum_fast options]
        python3 join_exact.py enumcut C5K2|C5K3|C5K4 OUT.json [enum_fast options]   (fundamental-domain cut, §5f)
            enum and enumcut record their mode in <jobs dir>/join_mode.json and refuse to resume a jobs dir made by the
            other one, or one with files but no record. The record is published with os.link, so the claim is
            exclusive even for runs started together (jobdir_claim_test.py). enumcut's default jobs dir is
            ../antihole/jobs/NAME-cut.
        python3 join_exact.py merge C5K2|C5K3|C5K4|A7K1 OUT.json --jobs DIR [--workers 4] [--wide]   (merge_par.py: enum_fast's final phase in parallel; 2-byte path for n > 8 or --wide)
        python3 join_exact.py bern C5K2|C5K3|C5K4|A7K1|A7K2 OUT.json [K]
        python3 join_exact.py stab C5K4|A7K1|A7K2     (../antihole/stab_check.py, unchanged)
The enumeration and the Bernstein check are exactly those of ../antihole/NOTES.md §2 (exact certificates; the LP only
steers the search), so their verdicts carry over.  Needs numpy and scipy, as the antihole scripts do."""
import itertools, math, os, runpy, sys, types

HERE = os.path.dirname(os.path.abspath(__file__))
AH = os.path.normpath(os.path.join(HERE, '..', 'antihole'))
sys.path.insert(0, AH)
import graphs as AG  # noqa: E402  ../antihole/graphs.py
sys.path.insert(0, HERE)
from join_check import join_graph, side_graph  # noqa: E402


JOINS = {'C5K2': 2, 'C5K3': 3, 'C5K4': 4}   # C5 v K<m>: the size m of the clique side


def graph(name):
    if name == 'A7K1': return graph_A7K1()
    if name == 'A7K2': return graph_antihole_clique(2)
    if name not in JOINS: return AG.graph(name)
    m = JOINS[name]
    n1, adj1, _, _ = side_graph('C5'); n2, adj2, _, _ = side_graph('K%d' % m)
    n, adj, indep = join_graph(n1, adj1, n2, adj2)
    alpha = max(bin(S).count('1') for S in indep)
    syms = []
    for r in range(5):
        for sw in itertools.permutations(range(5, 5 + m)):
            for refl in (False, True):
                rim = [((r - v) if refl else (v + r)) % 5 for v in range(5)]
                syms.append(rim + list(sw))
    assert len(syms) == len(set(map(tuple, syms))) == 10 * math.factorial(m)
    for p in syms:
        assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
    return n, adj, indep, alpha, syms


def graph_A7K1():
    return graph_antihole_clique(1)


def graph_antihole_clique(m):
    n1, adj1, _, _ = side_graph('A7'); n2, adj2, _, _ = side_graph('K%d' % m)
    n, adj, indep = join_graph(n1, adj1, n2, adj2)
    alpha = max(bin(S).count('1') for S in indep)
    assert n == 7 + m
    assert all((adj[i] >> j & 1) == (i != j and (i >= 7 or j >= 7 or (i - j) % 7 not in (1, 6)))
               for i in range(n) for j in range(n))
    assert len(indep) == 15 + m and alpha == 2
    syms = [[((r - v) if refl else (v + r)) % 7 for v in range(7)] + list(hubs)
            for r in range(7) for refl in (False, True) for hubs in itertools.permutations(range(7, n))]
    assert len(syms) == len(set(map(tuple, syms))) == 14 * math.factorial(m)
    for p in syms:
        assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
    return n, adj, indep, alpha, syms


def domain_rows(name):
    """The fundamental domain D of C5 v K<m> (NOTES.md §5f), as rows d with d.a >= 1: a_0 - a_i (i = 1..4: rim vertex 0
    is the strict rim maximum), a_1 - a_4 (reflection), a_5 - a_6, ..., a_{3+m} - a_{4+m} (clique side decreasing)."""
    m = JOINS[name]; n = 5 + m
    def row(i, j):
        r = [0] * n; r[i] = 1; r[j] = -1
        return tuple(r)
    return [row(0, i) for i in range(1, 5)] + [row(1, 4)] + [row(5 + k, 6 + k) for k in range(m - 1)]


def into_domain(P, syms, dom):
    """Move each row a of P into D by a symmetry: the first p in syms (in order) with a[p] in D, i.e. b_v = a_{p(v)},
    which is a's image under the automorphism p^-1. Rows with no such p (a tie on the rim or on the clique side) are
    dropped. Asserts that at most one p works for each row (D is a fundamental domain; §5f)."""
    import numpy as np
    Dm = np.array(dom, dtype=np.int64)
    out = np.zeros_like(P); hits = np.zeros(len(P), dtype=np.int64)
    for p in syms:
        Q = P[:, p]
        inD = ((Q @ Dm.T) >= 1).all(1)
        out[inD] = Q[inD]; hits += inD
    assert (hits <= 1).all(), 'two symmetries map a sample into D'
    return out[hits == 1]


MODE_FILE = 'join_mode.json'


def enum_jobdir(argv, cut):
    """The jobs directory an `enum`/`enumcut` run with enum_fast.py arguments argv (NAME OUT [options], in any order)
    will use (None: --cones writes no jobs), the --jobs value and the parsed graph NAME. The parser has enum_fast.py's
    option names, so abbreviations and argument order resolve the same way; run_enum_cut asserts that it agrees with
    enum_fast.py's own `args.jobs` and `args.name`. enum's default is enum_fast.py's (../antihole/jobs/NAME);
    enumcut's default is ../antihole/jobs/NAME-cut."""
    import argparse
    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument('name'); ap.add_argument('out'); ap.add_argument('--cones', action='store_true')
    for opt in ('--workers', '--split', '--jobs', '--samples', '--seed'): ap.add_argument(opt)
    a, _ = ap.parse_known_args(argv)
    if a.cones and not cut: return None, a.jobs, a.name   # enum_fast.py's cones path (n <= 7) exits before any job
    return a.jobs or os.path.join(AH, 'jobs', a.name + ('-cut' if cut else '')), a.jobs, a.name


def is_mode_tmp(f):
    """A claim's private temporary record (see claim_jobdir); an interrupted start can leave one behind."""
    return f.startswith('.' + MODE_FILE + '.') and f.endswith('.tmp')


def claim_jobdir(jobdir, cmd, name):
    """Record which command made a resumable jobs directory and refuse to resume it under another one. enum_fast.py
    skips every job whose job_<k>.json exists, and with --split 0 (one root job) `enum` and `enumcut` even have the same
    frontier.json, so without this check `enum` could silently reuse a cut job's leaves (3 040 instead of 34 360 rules
    on C5K2). The record is <jobdir>/join_mode.json = {"mode": cmd, "graph": name, "domain": D's rows or null}. A
    directory that has files but no record is refused too, whether it was given with --jobs or is the default.
    The claim is exclusive, also between runs started at the same moment: the complete record is written to a private
    temporary file in jobdir and published with os.link, which fails if join_mode.json already exists, so it never
    overwrites another run's record and is never seen half-written. Every run, winner or not, then validates the record
    that is in place, so exactly one mode and graph can pass for a directory. A temporary file left by an interrupted
    start is ignored (it is not a record, and enum_fast.py and merge_par.py read only frontier.json and job_*.json)."""
    import json, secrets
    want = {'mode': cmd, 'graph': name, 'domain': [list(d) for d in domain_rows(name)] if cmd == 'enumcut' else None}
    path = os.path.join(jobdir, MODE_FILE)
    os.makedirs(jobdir, exist_ok=True)
    new = False
    if not os.path.exists(path):
        stray = sorted(f for f in os.listdir(jobdir) if f != MODE_FILE and not is_mode_tmp(f))
        if stray and not os.path.exists(path):   # (a run that published a record meanwhile is validated below)
            raise SystemExit('jobs dir %s has files (%s) but no %s, so the command that made them is unknown: use a fresh '
                             '--jobs dir (if you know they come from `%s %s`, write %s to %s)'
                             % (jobdir, ', '.join(stray[:3]) + (', ...' if len(stray) > 3 else ''), MODE_FILE, cmd, name,
                                json.dumps(want), path))
        tmp = os.path.join(jobdir, '.%s.%d.%s.tmp' % (MODE_FILE, os.getpid(), secrets.token_hex(8)))
        try:
            with open(tmp, 'x') as f:
                json.dump(want, f); f.flush(); os.fsync(f.fileno())
            os.link(tmp, path)       # atomic, and FileExistsError if any run (this mode or another) published first
            new = True
        except FileExistsError:
            pass
        finally:
            if os.path.exists(tmp): os.unlink(tmp)
    try:
        have = json.load(open(path))
    except ValueError:
        raise SystemExit('jobs dir %s: %s is not valid JSON, so the command that made the directory is unknown: use a '
                         'fresh --jobs dir' % (jobdir, MODE_FILE))
    if have != want:
        h = have if isinstance(have, dict) else {}
        raise SystemExit('jobs dir %s was made by `join_exact.py %s %s`%s, not by this `%s %s` run: use a fresh --jobs dir'
                         % (jobdir, h.get('mode'), h.get('graph'),
                            ' with another domain' if h.get('mode') == cmd and h.get('graph') == name else '', cmd, name))
    print('jobs dir %s: %s `%s %s` run (%s)' % (jobdir, 'new' if new else 'resuming a', cmd, name,
                                               'written' if new else 'validated'), flush=True)


def run_enum_cut(script, name, jobdir, jobs_arg):
    """Run enum_fast.py (source unchanged) restricted to the fundamental domain D of §5f. The module is executed as
    'enum_fast_cut' (so its main() does not run on import) and three functions are wrapped before main() is called:
      samples(): every sample point is moved into D by a symmetry (into_domain), so every carried point satisfies D;
      descend(): the root (level 0 with no rows yet) starts with the rows of D, so every child test (samples, exact
                 2/3-row certificates, LP point, LP Farkas certificate) is made on the path rows plus D's rows;
      replay(): a job's node gets D's rows first, then its prefix rows, the same row order as the root DFS.
    Every other line (exact leaf witnesses, exact prune certificates, job files, frontier.json, final phase) is
    enum_fast.py's. The leaves are those rules whose realizing cone meets D; by §5f they meet every symmetry orbit."""
    mod = types.ModuleType('enum_fast_cut'); mod.__file__ = script
    sys.modules['enum_fast_cut'] = mod             # fork workers unpickle run_job from here
    exec(compile(open(script).read(), script, 'exec'), mod.__dict__)
    g = mod.__dict__
    assert (g['args'].jobs, g['args'].name) == (jobs_arg, name), (g['args'].jobs, g['args'].name, jobs_arg, name)
    g['jobdir'] = jobdir                             # enum_fast.py's run_job and main read this global
    claim_jobdir(jobdir, 'enumcut', name)
    dom = domain_rows(name); n, syms = g['n'], g['syms']
    assert all(len(d) == n for d in dom)
    samples0, descend0, replay0 = g['samples'], g['descend'], g['replay']

    said = []
    def samples():
        P = samples0(); Q = into_domain(P, syms, dom)
        if not said:       # once (fork workers inherit `said`)
            print('cut: %d of %d samples moved into D (%d with a tie dropped)' % (len(Q), len(P), len(P) - len(Q)), flush=True)
            said.append(1)
        return Q

    def descend(i, rows, rowset, pts, choice, leaves, stop):
        if i == 0 and not rows:
            rows, rowset = list(dom), set(dom)
        return descend0(i, rows, rowset, pts, choice, leaves, stop)

    def replay(prefix, P):
        rows, rowset, pts = replay0(prefix, P)
        rows = list(dom) + [d for d in rows if d not in set(dom)]
        return rows, set(rows), pts

    g['samples'], g['descend'], g['replay'] = samples, descend, replay
    print('cut: domain rows of %s: %s' % (name, dom), flush=True)
    g['main']()


def extra_ineqs(name):
    if name == 'A7K1': return [([1] * 7 + [0], 2), ([1] * 7 + [2], 2)]
    if name == 'A7K2': return [([1] * 7 + [0, 0], 2), ([1] * 7 + [2, 2], 2)]
    if name not in JOINS: return AG.extra_ineqs(name)
    return [([1] * 5 + [2] * JOINS[name], 2)]


def install_lp_guard(report_every=60):
    """HiGHS presolve can report a feasible system as infeasible: on C5K3 (job 939) {d.a >= 1, a >= 1} with 39 rows was
    declared infeasible, while presolve off returns a = (3, 2, 5, 10, 6, 7, 4, 9), which satisfies every row exactly.
    enum_fast.py then finds no Farkas certificate and stops (its asserts never let an LP verdict prune without an exact
    certificate). This guard retries any non-optimal linprog call once with presolve off and keeps the retry only if it
    is optimal (a rescue). It changes no verdict rule: an LP point is still checked exactly in integers, and a prune
    still needs an exact Farkas certificate. A truly infeasible system stays infeasible, so earlier runs are unaffected.
    Retries and rescues are counted in shared counters (fork workers inherit them); each rescue is printed to stderr
    when it happens, and the totals every report_every seconds (0: never) and at the end of `enum`."""
    import multiprocessing as mp, threading, time
    import scipy.optimize as so
    if getattr(so.linprog, 'guarded', False): return so.linprog
    plain = so.linprog
    ctx = mp.get_context('fork')
    retries, rescues = ctx.Value('q', 0), ctx.Value('q', 0)

    def linprog(*a, **kw):
        r = plain(*a, **kw)
        if r.status != 0:
            opts = dict(kw.get('options') or {}); opts['presolve'] = False
            r2 = plain(*a, **dict(kw, options=opts))
            with retries.get_lock(): retries.value += 1
            if r2.status == 0:
                with rescues.get_lock(): rescues.value += 1
                print('LP guard: rescue (HiGHS status %d with presolve, optimal without): %d rescues, %d retries so far'
                      % (r.status, rescues.value, retries.value), file=sys.stderr, flush=True)
                return r2
        return r
    linprog.guarded = True; linprog.retries = retries; linprog.rescues = rescues
    so.linprog = linprog
    if report_every:
        def report():
            while True:
                time.sleep(report_every)
                print(guard_totals(linprog), file=sys.stderr, flush=True)
        threading.Thread(target=report, daemon=True).start()
    return linprog


def guard_totals(lp):
    return 'LP guard totals: %d non-optimal HiGHS calls retried with presolve off, %d rescues' % (lp.retries.value, lp.rescues.value)


def main():
    if not __debug__: raise SystemExit('run with assertions enabled (no -O)')
    if len(sys.argv) < 3 or sys.argv[1] not in ('enum', 'enumcut', 'merge', 'bern', 'stab') or (sys.argv[1] != 'stab' and len(sys.argv) < 4):
        raise SystemExit(__doc__)
    mod = types.ModuleType('graphs'); mod.graph = graph; mod.extra_ineqs = extra_ineqs
    sys.modules['graphs'] = mod
    cmd = sys.argv[1]
    guard = install_lp_guard() if cmd in ('enum', 'enumcut') else None
    script = {'enum': os.path.join(AH, 'enum_fast.py'), 'enumcut': os.path.join(AH, 'enum_fast.py'),
              'merge': os.path.join(HERE, 'merge_par.py'),
              'bern': os.path.join(AH, 'bern_fast.py'), 'stab': os.path.join(AH, 'stab_check.py')}[cmd]
    if cmd in ('enum', 'enumcut'):
        jobdir, jobs_arg, name = enum_jobdir(sys.argv[2:], cmd == 'enumcut')   # the parsed NAME, not argv[2]
        if cmd == 'enumcut' and name not in JOINS: raise SystemExit('enumcut: only ' + ', '.join(JOINS))
        if cmd == 'enum' and jobdir: claim_jobdir(jobdir, 'enum', name)
    sys.argv = [script] + sys.argv[2:]
    if cmd == 'enumcut': run_enum_cut(script, name, jobdir, jobs_arg)
    else: runpy.run_path(script, run_name='__main__')
    if guard is not None: print(guard_totals(guard), flush=True)


if __name__ == '__main__':
    main()
