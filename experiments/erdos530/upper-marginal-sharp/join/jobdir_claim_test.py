#!/usr/bin/env python3
"""Regression for join_exact.py's jobs-dir claim (claim_jobdir, §5f "Resumable jobs"): concurrent and interrupted starts.

  A  (race)       In each of R fresh directories, two fork children call claim_jobdir(dir, 'enum', 'C5K2') and
                  claim_jobdir(dir, 'enumcut', 'C5K2'), their entry aligned by a barrier. Exactly one may return; the
                  other must stop with SystemExit, and the record must be the winner's.
  B  (worst case) As A, but each child waits at a second barrier inside os.link, i.e. after both have checked that the
                  directory has no record and no files. Still exactly one may return.
  C  (interrupted) A child is killed (os._exit) (1) after writing its temporary record but before publishing it, and
                  (2) after publishing it but before removing the temporary file. Then fresh enum and enumcut claims run
                  one after the other: in (1) the first claim wins and the second is refused (the stray temporary file
                  counts as neither a record nor a job file); in (2) the killed child's mode resumes and the other is
                  refused.
  D  (argument order) enum_jobdir returns the graph NAME however the options are ordered.
  E  (real CLI)   `join_exact.py enum C5K2` and `join_exact.py enumcut C5K2` (--split 0 --samples 0 --jobs DIR) are
                  started together in E fresh directories and stopped after 20 s. In each, exactly one prints a `new`
                  claim and the other exits 1 before any job; a fresh `enum C5K2` then either is refused (record
                  enumcut) or reruns job 0 (record enum, the job had not finished), never skipping it.
Usage: python3 -B jobdir_claim_test.py [--module PATH] [--rounds 200] [--cli 6]
  --module loads claim_jobdir from another copy of join_exact.py (for example the previous revision, to see A/B fail).
Exit status 0 iff every check passes."""
import argparse, importlib.util, json, multiprocessing as mp, os, re, shutil, subprocess, sys, tempfile, time

if not __debug__: raise SystemExit('run without -O: the checks are asserts')
HERE = os.path.dirname(os.path.abspath(__file__))
AH = os.path.normpath(os.path.join(HERE, '..', 'antihole'))
ap = argparse.ArgumentParser(usage=__doc__)
ap.add_argument('--module', default=os.path.join(HERE, 'join_exact.py'))
ap.add_argument('--rounds', type=int, default=200)
ap.add_argument('--cli', type=int, default=6)
a = ap.parse_args()
sys.path[:0] = [AH, HERE]
spec = importlib.util.spec_from_file_location('je_under_test', a.module)
JE = importlib.util.module_from_spec(spec); spec.loader.exec_module(JE)
ctx = mp.get_context('fork')
fails = []


def want(cmd):
    return {'mode': cmd, 'graph': 'C5K2', 'domain': [list(d) for d in JE.domain_rows('C5K2')] if cmd == 'enumcut' else None}


def child(d, cmd, bar, inner, kill):
    """Exit status 10: claim_jobdir returned; 11: it stopped with SystemExit; 9: killed on purpose."""
    sys.stdout = open(os.devnull, 'w')
    if inner is not None or kill:
        link0, unlink0 = os.link, os.unlink
        def link(src, dst):
            if inner is not None: inner.wait()
            if kill == 'before_link': os._exit(9)
            link0(src, dst)
        def unlink(p):
            if kill == 'after_link': os._exit(9)
            unlink0(p)
        os.link, os.unlink = link, unlink
    if bar is not None: bar.wait()
    try:
        JE.claim_jobdir(d, cmd, 'C5K2'); code = 10
    except SystemExit:
        code = 11
    os._exit(code)


RES = {10: 'ok', 11: 'refused'}


def race(root, rounds, worst):
    both = 0; bad_record = 0
    for r in range(rounds):
        d = os.path.join(root, '%s%03d' % ('B' if worst else 'A', r))
        bar = ctx.Barrier(2, timeout=30); inner = ctx.Barrier(2, timeout=30) if worst else None
        ps = {cmd: ctx.Process(target=child, args=(d, cmd, bar, inner, None)) for cmd in ('enum', 'enumcut')}
        for p in ps.values(): p.start()
        for p in ps.values(): p.join(60)
        res = {cmd: RES.get(p.exitcode, 'exit %s' % p.exitcode) for cmd, p in ps.items()}
        won = [c for c, v in res.items() if v == 'ok']
        if len(won) != 1: both += 1; continue
        if json.load(open(os.path.join(d, JE.MODE_FILE))) != want(won[0]): bad_record += 1
    return both, bad_record


def claim(d, cmd):
    p = ctx.Process(target=child, args=(d, cmd, None, None, None)); p.start(); p.join(60)
    return RES.get(p.exitcode, 'exit %s' % p.exitcode)


def check(label, ok):
    print('%-74s %s' % (label, 'ok' if ok else 'FAIL'), flush=True)
    if not ok: fails.append(label)


root = tempfile.mkdtemp(prefix='jobdir_claim_')
try:
    print('module under test:', os.path.relpath(a.module, HERE))
    for worst in (False, True):
        t = time.time(); both, bad = race(root, a.rounds, worst)
        check('%s: %d dirs, both modes admitted in %d, record != winner in %d (%.0f s)'
              % ('B worst case' if worst else 'A race', a.rounds, both, bad, time.time() - t), both == 0 and bad == 0)

    for kill in ('before_link', 'after_link'):
        d = os.path.join(root, 'C_' + kill)
        p = ctx.Process(target=child, args=(d, 'enum', None, None, kill)); p.start(); p.join(60)
        files = sorted(os.listdir(d))
        stray = [f for f in files if f.endswith('.tmp')]
        rec = JE.MODE_FILE in files
        check('C %s: killed enum left %s' % (kill, files), len(stray) == 1 and rec == (kill == 'after_link'))
        if kill == 'before_link':
            r1, r2 = claim(d, 'enumcut'), claim(d, 'enum')
            check('C before_link: then enumcut %s, enum %s' % (r1, r2), (r1, r2) == ('ok', 'refused'))
        else:
            r1, r2 = claim(d, 'enumcut'), claim(d, 'enum')
            check('C after_link: then enumcut %s, enum %s' % (r1, r2), (r1, r2) == ('refused', 'ok'))
        check('C %s: record is the first successful claim' % kill,
              json.load(open(os.path.join(d, JE.MODE_FILE))) == want('enumcut' if kill == 'before_link' else 'enum'))

    for argv in (['C3', 'o.json', '--split', '0'], ['--split', '0', 'C3', 'o.json', '--samples', '0', '--jobs', 'D'],
                 ['--jobs', 'D', '--samples', '0', 'C3', 'o.json'], ['--sp', '0', 'C5K2', 'o.json']):
        r = JE.enum_jobdir(argv, False)
        check('D enum_jobdir(%s) name %s' % (' '.join(argv), r[-1]), r[-1] == ('C5K2' if 'C5K2' in argv else 'C3'))

    if a.cli:
        cnt = {'enum': 0, 'enumcut': 0}; t = time.time()
        for r in range(a.cli):
            d = os.path.join(root, 'E%02d' % r); logs = {}
            ps = {}
            for cmd in ('enum', 'enumcut'):
                logs[cmd] = open(os.path.join(root, 'E%02d_%s.log' % (r, cmd)), 'w+')
                ps[cmd] = subprocess.Popen([sys.executable, '-B', a.module, cmd, 'C5K2', os.path.join(root, 'E%02d_%s.json' % (r, cmd)),
                                            '--split', '0', '--samples', '0', '--jobs', d], stdout=logs[cmd], stderr=subprocess.STDOUT)
            time.sleep(20)
            rc = {}
            for cmd, p in ps.items():
                rc[cmd] = p.poll()
                if rc[cmd] is None: p.kill(); p.wait()
            out = {}
            for cmd, f in logs.items():
                f.seek(0); out[cmd] = f.read(); f.close()
            new = [c for c in out if re.search(r'jobs dir \S+: new `%s C5K2` run' % c, out[c])]
            refused = [c for c in out if rc[c] == 1 and 'not by this' in out[c] and 'jobs to run' not in out[c]]
            ok = len(new) == 1 and refused == [c for c in out if c not in new]
            winner = new[0] if len(new) == 1 else None
            if winner: cnt[winner] += 1
            # a fresh, unmodified `enum C5K2` in the same directory
            f = subprocess.run(['timeout', '20', sys.executable, '-B', a.module, 'enum', 'C5K2', os.path.join(root, 'E%02d_fresh.json' % r),
                                '--split', '0', '--samples', '0', '--jobs', d], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            done = os.path.exists(os.path.join(d, 'job_00000.json'))
            if winner == 'enumcut':
                ok = ok and f.returncode == 1 and 'jobs to run' not in f.stdout
            elif winner == 'enum':
                ok = ok and ('jobs to run 1 already done 0' in f.stdout or (done and f.returncode == 0))
            check('E %02d: new %s, refused %s, fresh enum rc %s %s' % (r, new, refused, f.returncode,
                  'reruns job 0' if 'jobs to run 1 already done 0' in f.stdout else ('refused' if f.returncode == 1 else '?')), ok)
        print('E winners over %d CLI races: %s (%.0f s)' % (a.cli, cnt, time.time() - t))
finally:
    shutil.rmtree(root)
print('ALL PASS' if not fails else 'FAILED: %d checks' % len(fails))
sys.exit(1 if fails else 0)
