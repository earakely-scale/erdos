#!/usr/bin/env python3
"""Pilot on H5:m9#1 = K5 - e (t-d937dafe84): enumerate and certify every generic maximum-weight rule class
of a uniform random sample of star-order orbits.

For each sampled orbit, enum_star.StarEnumerator('H5:m9#1').rules(orbit) lists one witnessed full table per
Aut(H)-class (enum_star checks every witness and every prune exactly). Each class is then certified on the whole
box [0,1]^9 for the odd-set facet of S = V(H) (all 9 edges, bound 2) by ../alpha2/girth5.py's exact
de Casteljau bisection (certify). The Bernstein coefficients are those of girth5.root_values. They are computed
here with NumPy integer sums over the same split pairs, and are asserted equal to girth5.root_values on the first
and every 97th class of each orbit, and to lg_check.bern_coeffs (bound 0, negated) on the first class.
A violating corner would be rechecked with girth5.direct_value and reported, not hidden.

  python3 -B pilot_m9.py run OUTDIR --seed 530 --count 300 --workers 4 [--stop-after K] [--bound 2] [--ids ID ...]
  python3 -B pilot_m9.py report OUTDIR
  python3 -B pilot_m9.py export OUTDIR TSV WITNESSES_GZ     per-orbit table + witnesses (one gzipped JSON line per orbit)
  python3 -B pilot_m9.py unpack WITNESSES_GZ DIR            orbit files with the fields deletion_m9.py check reads

run draws the orbit ids with random.Random(seed).sample(range(orbits), count), writes them to OUTDIR/sample.json
(a resume asserts the same ids), and writes OUTDIR/orbit_<id>.json per finished orbit (atomic rename). A rerun
skips finished orbits, so the run resumes after any stop. --stop-after K stops after K newly finished orbits
(used for the resume demo). Exit status, over every orbit file of the sample (including orbits finished by an
earlier run): 1 if a class failed, else 3 if stopped early, else 0. report prints totals and a projection over all
orbits (exit status 1 if a class failed, else 3 if orbits are missing, else 0).
"""
import argparse
from array import array
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from multiprocessing import get_context
import os
from pathlib import Path
import random
import statistics
import sys
import time

if not __debug__:
    raise RuntimeError("run without -O so that all certificates are checked")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "alpha2"), str(HERE), str(HERE.parent)]
import numpy as np  # noqa: E402
import girth5 as G5  # noqa: E402  (imports alpha2_check)
import enum_star as ES  # noqa: E402
from linegraph import lg_check as LGC  # noqa: E402

NAME = "H5:m9#1"
GRAPH = ES.StarEnumerator(NAME)
M = len(GRAPH.edges)
SIZE = 1 << M
FULL = SIZE - 1
GROUPS = G5.split_patterns(M)
_pairs = np.array(list(combinations_with_replacement(range(SIZE), 2)), dtype=np.int64)
_X, _Y = _pairs[:, 0], _pairs[:, 1]
_index = np.array(G5.cube(M).index, dtype=np.int64)
_PAT = _index[_X] + _index[_Y]
_U = _X | _Y
_SCALE = np.array([scale for _, _, scale in GROUPS], dtype=np.int64)
_POP = np.array([bin(i).count("1") for i in range(SIZE)], dtype=np.int64)
assert len(GROUPS) == 3 ** M and int(_PAT.max()) == 3 ** M - 1


def odd_set():
    sets = [o for o in LGC.odd_sets(5, GRAPH.edges) if 2 * o[2] + 1 >= 5 and o[0] == 31]
    assert sets == [(31, FULL, 2)], sets
    return sets[0]


_ALL = np.arange(SIZE, dtype=np.int64)
_STRIDES = G5.cube(M).strides
_CORNERS = np.array([idx for _, idx in G5.cube(M).corners], dtype=np.int64)
_TRIPLES = [tuple(np.array(t, dtype=np.int64) for t in zip(*G5.cube(M).triples[v])) for v in range(M)]
# Root Bernstein coefficients of the odd-set sum lie in [0, 9] (each term pi(2 - pi) gamma^2 has coefficients in [0, 1]),
# so values lie in [0, 9 * SIZE] and |slack| < 2^16 for the bounds 2 and 19/10 (asserted per class below). Each cut at
# most quadruples max |c| (4a, 2(a + b), a + 2b + d), so up to NP_DEPTH = 20 every entry stays below 2^56 < 2^63.
NP_DEPTH = 20


def np_pivots(f):
    """alpha2_check.pivots(M, f) in NumPy: bit v of pv[Y] says v lies in f(Y + v)."""
    fa = np.asarray(f, dtype=np.int64)
    pv = np.zeros(SIZE, dtype=np.int64)
    for v in range(M):
        pv |= ((fa[_ALL | (1 << v)] >> v) & 1) << v
    return pv


def fast_values(f):
    """girth5.root_values(GROUPS, f), as NumPy integer sums (exact: every partial sum < 2^53)."""
    pv = np_pivots(f)
    s = np.bincount(_PAT, weights=_POP[pv[_X] & pv[_Y] & _U], minlength=3 ** M)
    si = np.rint(s).astype(np.int64)
    assert (si == s).all()
    return si * _SCALE


def np_certify(values, bound):
    """girth5.certify's bisection (same pivot index, axis rule and stack order) in exact int64 arithmetic.
    Returns (cuts, depth) as girth5.Statistics counts them, or None when girth5.certify itself must decide (a negative corner coefficient,
    i.e. a violation to report, or depth beyond NP_DEPTH)."""
    stack = [(bound.numerator * SIZE - bound.denominator * values, 0)]
    assert int(np.abs(stack[0][0]).max()) < 1 << 16
    cuts = maxdepth = 0
    while stack:
        c, depth = stack.pop()
        idx = int(np.argmin(c))
        if c[idx] >= 0:
            continue
        if (c[_CORNERS] < 0).any() or depth >= NP_DEPTH:
            return None
        middle = [v for v, step in enumerate(_STRIDES) if idx // step % 3 == 1]
        axis = max(middle, key=lambda v: int(c[idx - _STRIDES[v]]) + int(c[idx + _STRIDES[v]]))
        i, j, k = _TRIPLES[axis]
        a, b, d = c[i], c[j], c[k]
        mid = a + 2 * b + d
        left, right = np.empty_like(c), np.empty_like(c)
        left[i], left[j], left[k] = 4 * a, 2 * (a + b), mid
        right[i], right[j], right[k] = mid, 2 * (b + d), 4 * d
        stack.extend(((right, depth + 1), (left, depth + 1)))
        cuts += 1
        maxdepth = max(maxdepth, depth + 1)
    return cuts, maxdepth


def run_orbit(job):
    oid, bound_s, impl = job
    bound = Fraction(bound_s)
    t0 = time.process_time()
    enum_stats = {}
    from collections import Counter
    st = Counter()
    rules = list(GRAPH.rules(oid, st))
    enum_cpu = time.process_time() - t0
    t1 = time.process_time()
    cuts_hist, depth, failures = Counter(), 0, []
    digest = sha256()
    for j, r in enumerate(rules):
        f = list(r.table)
        digest.update(array("H", f).tobytes())
        npvalues = fast_values(f)
        if impl == "np_certify":
            res = np_certify(npvalues, bound)
            cuts = None if res is None else res[0]
            if res is not None and j % 97:
                cuts_hist[cuts] += 1
                depth = max(depth, res[1])
                continue
        values = npvalues.tolist()
        if j % 97 == 0:
            assert values == G5.root_values(GROUPS, f)
        if j == 0:
            assert LGC.bern_coeffs(f, M, FULL, 0) == [-v for v in values]
        stats = G5.Statistics()
        bad = G5.certify(values, bound, stats, None, M)
        if impl == "np_certify" and j % 97 == 0:  # cross-check: same verdict and the same number of cuts
            (girth5_cuts, _), = stats.histogram.items() if bad is None else ((None, 0),)
            assert (res is None) if bad is not None else (res is None or res == (girth5_cuts, stats.depth))
        if bad is None:
            (cuts, _), = stats.histogram.items()
            cuts_hist[cuts] += 1
            depth = max(depth, stats.depth)
        else:
            pi, value = bad
            assert G5.direct_value(f, pi) == value > bound
            assert list(r.table) == LGC.rule(GRAPH.edges, GRAPH.closed, r.weights, False)
            failures.append(dict(weights=list(r.weights), pi=[str(x) for x in pi], value=str(value)))
    cert_cpu = time.process_time() - t1
    enum_stats = dict(sorted(st.items()))
    return dict(graph=NAME, orbit=oid, bound=bound_s, impl=impl, classes=len(rules), labelled=sum(r.orbit_size for r in rules),
                certified=len(rules) - len(failures), failed=len(failures), failures=failures[:20],
                cuts=dict(sorted(cuts_hist.items())), max_depth=depth, enum_stats=enum_stats,
                tables_sha256=digest.hexdigest(), enum_cpu=round(enum_cpu, 3), cert_cpu=round(cert_cpu, 3),
                witnesses=[list(r.weights) for r in rules], orbit_sizes=[r.orbit_size for r in rules])


def cmd_run(args):
    out = Path(args.outdir)
    out.mkdir(parents=True, exist_ok=True)
    norbits = len(GRAPH.orbits)
    if args.ids:  # explicit orbit ids (resume demo and negative control); seed and count are then unused
        ids = args.ids
        assert len(set(ids)) == len(ids) and all(0 <= i < norbits for i in ids)
        meta = dict(graph=NAME, orbits=norbits, seed=None, count=len(ids), ids=ids, bound=args.bound)
    else:
        ids = random.Random(args.seed).sample(range(norbits), args.count)
        meta = dict(graph=NAME, orbits=norbits, seed=args.seed, count=args.count, ids=ids, bound=args.bound)
    sp = out / "sample.json"
    if sp.exists():
        assert json.loads(sp.read_text()) == meta, "sample.json differs: use a new OUTDIR"
    else:
        sp.write_text(json.dumps(meta) + "\n")
    odd_set()
    todo = [i for i in ids if not (out / f"orbit_{i:04d}.json").exists()]
    print(f"{NAME} orbits={norbits} sample seed={meta['seed']} count={meta['count']} todo={len(todo)} "
          f"bound={args.bound} workers={args.workers}", flush=True)
    done = failed = 0
    with get_context("fork").Pool(args.workers) as pool:
        for res in pool.imap_unordered(run_orbit, [(i, args.bound, args.impl) for i in todo], chunksize=1):
            tmp = out / f".orbit_{res['orbit']:04d}.tmp"
            tmp.write_text(json.dumps(res, separators=(",", ":")) + "\n")
            os.replace(tmp, out / f"orbit_{res['orbit']:04d}.json")
            done += 1
            failed += res["failed"] > 0
            print(f"orbit={res['orbit']} classes={res['classes']} labelled={res['labelled']} failed={res['failed']} "
                  f"cuts={res['cuts']} enum_cpu={res['enum_cpu']} cert_cpu={res['cert_cpu']} "
                  f"[{done}/{len(todo)}] {time.strftime('%H:%M:%S')}", flush=True)
            if args.stop_after and done >= args.stop_after and done < len(todo):
                pool.terminate()
                print(f"stopped after {done} orbits (--stop-after)", flush=True)
                break
    print(f"run end: {done} orbits written, {failed} with a failing class", flush=True)
    # The verdict covers every orbit file of the sample, including those finished by an earlier run, so a restart
    # after a failure still exits 1 (review 44600).
    saved = [json.loads((out / f"orbit_{i:04d}.json").read_text())
             for i in ids if (out / f"orbit_{i:04d}.json").exists()]
    assert all(r["bound"] == args.bound and r["orbit"] in ids for r in saved)
    bad = sorted(r["orbit"] for r in saved if r["failed"] > 0)
    print(f"verdict: {len(saved)}/{len(ids)} orbits finished, {len(bad)} with a failing class "
          f"({sum(r['failed'] for r in saved)} failing classes){': orbits ' + str(bad[:20]) if bad else ''}", flush=True)
    return 1 if bad else (3 if len(saved) < len(ids) else 0)


def cmd_report(args):
    out = Path(args.outdir)
    meta = json.loads((out / "sample.json").read_text())
    res = [json.loads((out / f"orbit_{i:04d}.json").read_text())
           for i in meta["ids"] if (out / f"orbit_{i:04d}.json").exists()]
    n, N = len(res), meta["orbits"]
    classes = [r["classes"] for r in res]
    cpu = [r["enum_cpu"] + r["cert_cpu"] for r in res]
    print(f"{meta['graph']} sample seed={meta['seed']} finished {n}/{meta['count']} orbits of {N}")
    print(f"classes={sum(classes)} labelled={sum(r['labelled'] for r in res)} certified={sum(r['certified'] for r in res)} "
          f"failed={sum(r['failed'] for r in res)} enum_cpu={sum(r['enum_cpu'] for r in res):.1f}s "
          f"cert_cpu={sum(r['cert_cpu'] for r in res):.1f}s (all checkers)")
    for impl in sorted({r.get("impl", "girth5") for r in res}):
        sub = [r for r in res if r.get("impl", "girth5") == impl]
        print(f"  checker {impl}: {len(sub)} orbits, {sum(r['classes'] for r in sub)} classes, "
              f"cert_cpu={sum(r['cert_cpu'] for r in sub):.1f}s, enum_cpu={sum(r['enum_cpu'] for r in sub):.1f}s")
    if n >= 2:
        fpc = ((N - n) / (N - 1)) ** 0.5
        projected = {}
        for label, xs in (("classes per orbit", classes), ("enum CPU s per orbit", [r["enum_cpu"] for r in res]),
                          ("enum+cert CPU s per orbit (mixed checkers)", cpu)):
            mean, sd = statistics.fmean(xs), statistics.stdev(xs)
            # simple random sample without replacement: standard error with the finite-population correction
            se = sd / n ** 0.5 * fpc
            projected[label] = (mean * N, se * N)
            print(f"{label}: mean={mean:.1f} sd={sd:.1f} min={min(xs)} max={max(xs)}; projected total over {N} orbits "
                  f"= {mean * N:.4g} +- {1.96 * se * N:.3g} (95%, normal approx.)")
        # Certification CPU per checker: ratio estimator (cert CPU per class) on the orbits that used the checker,
        # times the projected class total. The total with enumeration is estimated from the paired per-orbit values
        # (enumeration CPU and class count are strongly correlated, so their errors must not be added in quadrature;
        # review 44600): the linearized standard error uses z_i = enum_i + ratio * classes_i over all sampled orbits,
        # and a paired bootstrap (orbits resampled with their enum, classes and cert values together, ratio
        # recomputed per draw) gives a second estimate; both carry the finite-population correction.
        enum = [r["enum_cpu"] for r in res]
        print(f"correlation(enum CPU, classes) over {n} orbits = {statistics.correlation(enum, classes):.4f}")
        total, total_se = projected["classes per orbit"]
        enum_total, enum_se = projected["enum CPU s per orbit"]
        for impl in sorted({r.get("impl", "girth5") for r in res}):
            sub = [r for r in res if r.get("impl", "girth5") == impl]
            if len(sub) < 2:
                continue
            x = [r["classes"] for r in sub]
            y = [r["cert_cpu"] for r in sub]
            ratio = sum(y) / sum(x)
            k = len(sub)
            se_ratio = (sum((b - ratio * a) ** 2 for a, b in zip(x, y)) / (k * (k - 1))) ** 0.5 / statistics.fmean(x)
            cert = ratio * total
            cert_se = cert * ((se_ratio / ratio) ** 2 + (total_se / total) ** 2) ** 0.5
            z = [r["enum_cpu"] + ratio * r["classes"] for r in res]
            lin_se = N * statistics.stdev(z) / n ** 0.5 * fpc
            lin_se = (lin_se ** 2 + (se_ratio * total) ** 2) ** 0.5  # plus the ratio's own sampling error
            rng = random.Random(0)
            draws = []
            for _ in range(args.bootstrap):
                pick = rng.choices(res, k=n)
                xs = [r["classes"] for r in pick if r.get("impl", "girth5") == impl]
                if not xs:
                    continue
                rb = sum(r["cert_cpu"] for r in pick if r.get("impl", "girth5") == impl) / sum(xs)
                draws.append(N * (statistics.fmean(r["enum_cpu"] for r in pick)
                                  + rb * statistics.fmean(r["classes"] for r in pick)))
            boot_se = statistics.stdev(draws) * fpc
            est = cert + enum_total
            print(f"checker {impl}: {k} orbits, {sum(x)} classes, {sum(y):.1f} s cert CPU, {1000 * ratio:.2f} ms per class "
                  f"(+- {1960 * se_ratio:.2f}); projected cert CPU {cert:.4g} +- {1.96 * cert_se:.3g} s; "
                  f"with enumeration {est / 3600:.2f} core-h, 95% +- {1.96 * lin_se / 3600:.2f} (paired, linearized) "
                  f"+- {1.96 * boot_se / 3600:.2f} (paired bootstrap, {len(draws)} draws, seed 0); "
                  f"standard error {lin_se / 3600:.2f} / {boot_se / 3600:.2f} core-h")
    return 1 if any(r["failed"] for r in res) else (3 if n < meta["count"] else 0)


TSV_FIELDS = ("orbit", "impl", "classes", "labelled", "certified", "failed", "max_depth", "cuts", "enum_cpu", "cert_cpu",
              "tables_sha256")


def cmd_export(args):
    import gzip
    out = Path(args.outdir)
    meta = json.loads((out / "sample.json").read_text())
    res = [json.loads((out / f"orbit_{i:04d}.json").read_text()) for i in sorted(meta["ids"])]
    with open(args.tsv, "w") as tsv:
        tsv.write(f"# {meta['graph']} pilot: seed={meta['seed']} count={meta['count']} of {meta['orbits']} orbits, "
                  f"bound={meta['bound']}; ids = random.Random(seed).sample(range(orbits), count); impl girth5 = "
                  f"girth5.certify on every class, np_certify = NumPy int64 bisection + girth5.certify on every 97th\n")
        tsv.write("\t".join(TSV_FIELDS) + "\n")
        for r in res:
            row = dict(r, impl=r.get("impl", "girth5"), cuts=json.dumps(r["cuts"], separators=(",", ":")))
            tsv.write("\t".join(str(row[k]) for k in TSV_FIELDS) + "\n")
    with gzip.GzipFile(args.witnesses, "wb", mtime=0) as gz:
        gz.write((json.dumps(meta, separators=(",", ":")) + "\n").encode())
        for r in res:
            gz.write((json.dumps([r["orbit"], r["tables_sha256"], r["witnesses"]], separators=(",", ":")) + "\n").encode())
    print(f"exported {len(res)} orbits, {sum(r['classes'] for r in res)} classes")
    return 0


def cmd_unpack(args):
    import gzip
    out = Path(args.outdir)
    out.mkdir(parents=True, exist_ok=True)
    with gzip.open(args.witnesses, "rt") as gz:
        meta = json.loads(next(gz))
        n = 0
        for line in gz:
            oid, digest, witnesses = json.loads(line)
            (out / f"orbit_{oid:04d}.json").write_text(json.dumps(dict(
                graph=meta["graph"], orbit=oid, classes=len(witnesses), tables_sha256=digest, witnesses=witnesses)))
            n += 1
    assert n == meta["count"]
    print(f"unpacked {n} orbit files into {out}")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("outdir")
    r.add_argument("--seed", type=int, default=530)
    r.add_argument("--count", type=int, default=300)
    r.add_argument("--workers", type=int, default=4)
    r.add_argument("--stop-after", type=int, default=0)
    r.add_argument("--ids", type=int, nargs="+", help="explicit orbit ids instead of the random sample")
    r.add_argument("--impl", choices=["girth5", "np_certify"], default="np_certify",
                   help="girth5: girth5.certify on every class; np_certify: exact int64 NumPy bisection with "
                        "girth5.certify on every 97th class (same cuts asserted) and on any undecided class")
    r.add_argument("--bound", default="2", help="2 for the facet; 19/10 for the negative control")
    p = sub.add_parser("report")
    p.add_argument("outdir")
    p.add_argument("--bootstrap", type=int, default=20000, help="paired bootstrap draws (seed 0)")
    e = sub.add_parser("export")
    e.add_argument("outdir")
    e.add_argument("tsv")
    e.add_argument("witnesses")
    u = sub.add_parser("unpack")
    u.add_argument("witnesses")
    u.add_argument("outdir")
    args = ap.parse_args()
    sys.exit(dict(run=cmd_run, report=cmd_report, export=cmd_export, unpack=cmd_unpack)[args.cmd](args))


if __name__ == "__main__":
    main()
