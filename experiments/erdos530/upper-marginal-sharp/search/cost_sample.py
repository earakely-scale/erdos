#!/usr/bin/env python3
"""Measured cost estimate of the (C_max) search on n vertices.

usage: cost_sample.py N OUT.jsonl [--classify K] [--sample S] [--cap SECONDS] [--budget SECONDS] [--cache DIR] [--seed X]

1. Classify: the share of connected graphs that must be searched (not skipped by skip_reason). With
   --cache DIR holding graphs<N>.json (graphs.all_graphs; n <= 9 in minutes) it uses every connected
   graph, or K of them drawn uniformly; otherwise K random labelled graphs G(N, 1/2), conditioned on
   being connected (labelled sampling weighs a class by N!/|Aut|; at N = 10 about 81% of all graphs are
   asymmetric, so the bias is small, and the N = 9 runs measure it).
2. Time: S of the graphs to be searched, drawn uniformly, each run with search_graph under a CPU-time
   cap (ITIMER_PROF); a capped graph counts as `cap` seconds, so the estimate is then a lower bound.
   --budget B times the same path as `cmax_search.py --budget B` (exact pass, certify fallback after B
   CPU seconds); each record says which mode finished it.
Each graph is one JSON line in OUT.jsonl; the last line is the summary (share searched, CPU seconds per
searched graph: mean, median, max, the count capped; peak RSS). Estimated total CPU =
(#connected graphs) x (share searched) x (mean CPU per searched graph).
Not resumable (a sample); rerun with another --seed to add samples."""
import argparse, json, os, random, resource, signal, sys, time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cmax_search as C
import graphs as Gr

CONNECTED = {5: 21, 6: 112, 7: 853, 8: 11117, 9: 261080, 10: 11716571, 11: 1006700565}  # OEIS A001349


class Capped(Exception):
    pass


def on_prof(signum, frame):
    raise Capped()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("out")
    ap.add_argument("--classify", type=int, default=0, help="0 = every cached graph")
    ap.add_argument("--sample", type=int, default=20)
    ap.add_argument("--cap", type=float, default=600)
    ap.add_argument("--budget", type=float, default=None, help="as cmax_search.py --budget")
    ap.add_argument("--cache", default=None)
    ap.add_argument("--seed", type=int, default=530)
    ap.add_argument("--q", default="1/20,1/10,1/5,1/3,1/2,2/3,4/5,9/10")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    qs = [Fr(s) for s in a.q.split(",")]
    n = a.n
    t0 = time.time()
    if a.cache and os.path.exists(os.path.join(a.cache, f"graphs{n}.json")):
        pool = [g for g in Gr.all_graphs(n, a.cache) if Gr.is_connected(g)]
        if a.classify:
            pool = rng.sample(pool, a.classify)
        how = "uniform over isomorphism classes" + ("" if a.classify else " (all)")
    else:
        pool = []
        while len(pool) < a.classify:
            adj = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < 0.5:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
            if Gr.is_connected(adj):
                pool.append(tuple(adj))
        how = "random labelled G(n, 1/2), connected"
    reasons = {}
    todo = []
    for g in pool:
        why = C.skip_reason(g)
        reasons[why or "search"] = reasons.get(why or "search", 0) + 1
        if not why:
            todo.append(g)
    share = len(todo) / len(pool)
    print(f"n={n}: classified {len(pool)} ({how}) in {time.time() - t0:.0f}s: {reasons}, share searched {share:.4f}",
          flush=True)
    signal.signal(signal.SIGPROF, on_prof)
    cpus = []
    capped = 0
    with open(a.out, "w") as fh:
        for g in rng.sample(todo, min(a.sample, len(todo))):
            c0 = time.process_time()
            signal.setitimer(signal.ITIMER_PROF, a.cap)
            try:
                worst, st = C.search_graph(g, qs, budget=a.budget)
                signal.setitimer(signal.ITIMER_PROF, 0)
                rec = {"adj": list(g), **st, "cpu": round(time.process_time() - c0, 3),
                       "worst": {str(q): round(worst[q][0], 9) for q in qs}}
                cpus.append(rec["cpu"])
            except Capped:
                capped += 1
                rec = {"adj": list(g), "cpu": f">={a.cap}"}
                cpus.append(a.cap)
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            print(json.dumps(rec)[:300], flush=True)
        s = sorted(cpus)
        mean = sum(s) / len(s) if s else 0
        summ = {"summary": True, "n": n, "classified": len(pool), "how": how, "reasons": reasons,
                "share_searched": round(share, 5), "timed": len(s), "capped": capped, "cap": a.cap, "budget": a.budget,
                "cpu_mean": round(mean, 2), "cpu_median": s[len(s) // 2] if s else None, "cpu_max": s[-1] if s else None,
                "peak_rss_MB": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1),
                "est_cpu_hours": round(CONNECTED.get(n, 0) * share * mean / 3600, 1),
                "est_is_lower_bound": capped > 0}
        fh.write(json.dumps(summ) + "\n")
        print(json.dumps(summ), flush=True)


if __name__ == "__main__":
    main()
