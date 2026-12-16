"""Tests for the `prefix T r` mode of s7_graphs.c (S7prefix.md).

    python3 -IB s7_prefix_test.py regress MAIN_BINARY NEW_BINARY
    python3 -IB s7_prefix_test.py partition NEW_BINARY [--r2 G6:I:TOP ...]
    python3 -IB s7_prefix_test.py detect NEW_BINARY

regress:   survey, threshold, evaluate and scores print the same output with
           both binaries apart from cpu=.
partition: for each pattern (I, e0) and T, the whole-pattern threshold run and
           the r = 1 prefix lines (one C run per line; also r = 2 for the --r2
           patterns) all report above=0, each line covers (m-1-r)! tails, and
           sum(line nodes) = whole nodes + sum_{d<r} R_d ((m-1-d)!/(m-1-r)! - 1),
           where R_d is the number of depth-d prefix-path nodes the whole run
           visits (R_0 = 1; R_1 = number of r = 1 lines with nodes >= 2).
detect:    on cached graphs, at T = max - 1 some r = 1 line of the cached
           witness's pattern reports above=1, and its order (checked as survey
           does and by the C `evaluate` mode) has B = max and starts with that
           line's prefix; at T = max every line reports above=0.
"""
import argparse
import json
import math
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import s7_graphs as S  # noqa: E402
from s7_threshold_test import decode, evaluate_order  # noqa: E402

if not __debug__:
    raise SystemExit("This checker requires assertions")

JOBS = 4
M19 = "JW??ww[O{w?"  # part D's m = 19 graph (t-f2fc0f8ef3)
# (graph6, I, e0): whole-pattern runs at T = 2 * 2^n; the first three are the
# single-pattern part D sub-runs named in t-46df7e7f2a.
PATTERNS = [(M19, 10, 8), (M19, 79, 9), (M19, 25, 15),
            ("J??W?QQWrE?", None, None)]  # m = 14: its first pattern
R2 = [(M19, 25, 15), ("J??W?QQWrE?", 0, 0)]


def fields(output):
    return dict(f.split("=") for f in output.split())


def run_prefix(binary, adj, t, r, lines):
    data = "".join(" ".join(map(str, line)) + "\n" for line in lines)
    res = fields(S.run(binary, "prefix", adj, data, (t, r)))
    assert res["threshold"] == str(t) and res["above"] in "01"
    assert ("scaled" in res) == (res["above"] == "1")
    assert int(res["requests"]) == len(lines)
    m = len(S.edges(adj))
    assert int(res["tails"]) == len(lines) * math.factorial(m - 1 - r), res
    return res


def run_whole(binary, adj, t, i, e0):
    res = fields(S.run(binary, "threshold", adj, f"{i} {e0}\n", (t,)))
    m = len(S.edges(adj))
    assert int(res["tails"]) == math.factorial(m - 1)
    return res


def prefix_lines(m, i, e0, r):
    out = [[i, e0]]
    for _ in range(r):
        out = [line + [e] for line in out for e in range(m) if e not in line[1:]]
    return out


def strip_cpu(text):
    return " ".join(f for f in text.split() if not f.startswith("cpu="))


def regress(main_bin, new_bin):
    pool = ThreadPoolExecutor(JOBS)
    cases = []
    for g6 in ("J???Wwkof_?", "J??W?QQWrE?"):  # the S7threshold.md CLI pair
        adj = decode(g6)
        reps, _, _ = S.pattern_orbits(adj)
        data = "".join(f"{i} {top}\n" for i, top in reps)
        cases.append((g6, adj, "threshold", data, (2 << len(adj),)))
        cases.append((g6, adj, "threshold", data, ((2 << len(adj)) - 1,)))
        cases.append((g6, adj, "survey", data, ()))
    for g6 in ("DLo", "J???Wwkof_?"):
        adj = decode(g6)
        m, n = len(S.edges(adj)), len(adj)
        order = list(range(m))[::-1]
        cases.append((g6, adj, "evaluate",
                      " ".join(map(str, order)) + " " + " ".join(map(str, range(n))) + "\n",
                      ()))
        cases.append((g6, adj, "scores", " ".join(map(str, order)) + "\n", ()))

    def both(case):
        g6, adj, mode, data, extra = case
        a = S.run(main_bin, mode, adj, data, extra)
        b = S.run(new_bin, mode, adj, data, extra)
        return case, a, b

    for (g6, adj, mode, data, extra), a, b in pool.map(both, cases):
        same = strip_cpu(a) == strip_cpu(b)
        head = strip_cpu(a)[:150]
        print(f"{mode} {' '.join(map(str, extra))} {g6}: identical apart from cpu: {same}"
              f" ({len(a)} bytes) {head}", flush=True)
        assert same
    print(f"regress: {len(cases)} runs identical apart from cpu. PASS")


def first_pattern(g6):
    adj = decode(g6)
    reps, _, _ = S.pattern_orbits(adj)
    return reps[0]


def partition(new_bin, r2):
    pool = ThreadPoolExecutor(JOBS)
    pats = []
    for g6, i, e0 in PATTERNS:
        if i is None:
            i, e0 = first_pattern(g6)
        pats.append((g6, i, e0))
    r2 = [tuple(x) for x in r2] if r2 else R2
    jobs = []  # (key, fn)
    for g6, i, e0 in pats:
        adj = decode(g6)
        t = 2 << len(adj)
        m = len(S.edges(adj))
        jobs.append(((g6, i, e0, 0, None), lambda adj=adj, t=t, i=i, e0=e0:
                     run_whole(new_bin, adj, t, i, e0)))
        for r in (1, 2) if (g6, i, e0) in r2 else (1,):
            for line in prefix_lines(m, i, e0, r):
                jobs.append(((g6, i, e0, r, tuple(line)),
                             lambda adj=adj, t=t, r=r, line=line:
                             run_prefix(new_bin, adj, t, r, [line])))
    print(f"partition: {len(jobs)} C runs on {len(pats)} patterns, {JOBS} at a time",
          flush=True)
    results = dict(zip([k for k, _ in jobs], pool.map(lambda j: j[1](), jobs)))
    for g6, i, e0 in pats:
        adj = decode(g6)
        m = len(S.edges(adj))
        whole = results[(g6, i, e0, 0, None)]
        assert whole["above"] == "0"
        wn = int(whole["nodes"])
        r1 = [v for k, v in results.items() if k[:4] == (g6, i, e0, 1)]
        for r in (1, 2) if (g6, i, e0) in r2 else (1,):
            lines = [v for k, v in results.items() if k[:4] == (g6, i, e0, r)]
            assert len(lines) == math.perm(m - 1, r)
            assert all(v["above"] == "0" for v in lines)
            tails = sum(int(v["tails"]) for v in lines)
            assert tails == math.factorial(m - 1)
            nodes = sum(int(v["nodes"]) for v in lines)
            reach = [1, sum(int(v["nodes"]) >= 2 for v in r1)]
            extra = sum(reach[d] * (math.perm(m - 1 - d, r - d) - 1) for d in range(r))
            cpu = sum(float(v["cpu"]) for v in lines)
            print(f"{g6} I={i} e0={e0} m={m} T={2 << len(adj)}: whole nodes={wn} "
                  f"cpu={float(whole['cpu']):.1f}; r={r}: {len(lines)} lines, all above=0, "
                  f"tails={tails} = (m-1)!, nodes={nodes} = whole + {extra} "
                  f"(R={reach[:r]}): {nodes == wn + extra}; max line nodes="
                  f"{max(int(v['nodes']) for v in lines)} cpu={cpu:.1f}", flush=True)
            assert nodes == wn + extra
    print(f"partition: {len(pats)} patterns, r=1 all and r=2 for {len(r2)}. PASS")


DETECT = ["DLo", "F@Ue?", "H??HmRo", "J???W_`PSp?", "J??W?QQWrE?", "J???Wwkof_?"]


def detect(new_bin):
    cache = {}
    for line in (HERE / "logs" / "s7_graphs11.jsonl").read_text().splitlines():
        record = json.loads(line)
        cache[record["key"]] = record["result"]
    pool = ThreadPoolExecutor(JOBS)
    maxima = set()
    for g6 in DETECT:
        adj = decode(g6)
        n, m = len(adj), len(S.edges(adj))
        reps, _, _ = S.pattern_orbits(adj)
        k = min(S.chunks_for(m), len(reps))
        exact = [cache[f"{g6} {j}/{k}"] for j in range(k)]
        best = max(exact, key=lambda r: int(r["scaled"]))
        top = int(best["scaled"])
        i = int(best["I"])
        e0 = int(best["order"].split(",")[0])
        lines = prefix_lines(m, i, e0, 1)
        low = list(pool.map(lambda ln: run_prefix(new_bin, adj, top - 1, 1, [ln]), lines))
        at = list(pool.map(lambda ln: run_prefix(new_bin, adj, top, 1, [ln]), lines))
        assert all(v["above"] == "0" for v in at)
        hits = [(ln, v) for ln, v in zip(lines, low) if v["above"] == "1"]
        assert hits
        for ln, v in hits:
            assert int(v["scaled"]) >= top
            value, wi, order, _ = S.check_witness(adj, n, v)
            assert wi == i and list(order[:2]) == ln[1:], (ln, order)
            bsum = evaluate_order(new_bin, adj, order, wi)
            assert bsum << wi.bit_count() == int(v["scaled"]) == top
        maxima.add(Fraction(top, 1 << n))
        print(f"{g6} n={n} m={m}: max B = {Fraction(top, 1 << n)}; pattern I={i} e0={e0}, "
              f"{len(lines)} r=1 lines; T=max-1: above=1 on lines e1 in "
              f"{[ln[2] for ln, _ in hits]}, witnesses verified (survey check + evaluate, "
              f"order starts with the line prefix); T=max: all above=0. PASS", flush=True)
    assert maxima - {Fraction(2)}
    print(f"detect: {len(DETECT)} graphs, maxima {sorted(map(str, maxima))}. PASS")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("regress")
    a.add_argument("main_binary", type=Path)
    a.add_argument("new_binary", type=Path)
    b = sub.add_parser("partition")
    b.add_argument("new_binary", type=Path)
    b.add_argument("--r2", nargs="*", default=None,
                   help="patterns G6:I:TOP that also get all r = 2 lines")
    c = sub.add_parser("detect")
    c.add_argument("new_binary", type=Path)
    args = ap.parse_args()
    if args.cmd == "regress":
        regress(args.main_binary.resolve(), args.new_binary.resolve())
    elif args.cmd == "partition":
        r2 = None
        if args.r2:
            r2 = [(g, int(i), int(t)) for g, i, t in (x.split(":") for x in args.r2)]
        partition(args.new_binary.resolve(), r2)
    else:
        detect(args.new_binary.resolve())


if __name__ == "__main__":
    main()
