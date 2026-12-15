#!/usr/bin/env python3
"""Summary of results files (results_n<N>*.jsonl, or results_<FILE>.part*.jsonl from --graphs): graph
counts by skip reason, searched graphs, worst clique value per q over all searched graphs, the exact
(Fractions) values recorded near 1, violations, and total time.

Records are deduplicated by (adj, line index): a graph searched twice (an interrupted shard rerun) counts
once, preferring an exact record (no "mode" or mode "exact") over a certify record. Certify records
(--budget fallback) certify "no rule exceeds 1 + 1e-9 at any q" but their worst values are only lower
bounds, so the worst values per q are reported over exact records, and the certify records separately.

usage: summarize.py [--write MERGED.jsonl] FILES...   (--write saves the deduplicated records, in input order)"""
import json, sys
from collections import Counter
args = sys.argv[1:]
write = None
if args[:1] == ["--write"]:
    write, args = args[1], args[2:]
raw = [json.loads(l) for p in args for l in open(p)]
recs, seen = [], {}
for r in raw:
    if "adj" not in r:
        recs.append(r)
        continue
    k = (tuple(r["adj"]), r.get("i"))
    if k in seen:
        old = recs[seen[k]]
        if old.get("mode", "exact") != "exact" and r.get("mode", "exact") == "exact":
            recs[seen[k]] = r
        continue
    seen[k] = len(recs)
    recs.append(r)
if len(raw) != len(recs):
    print(f"(deduplicated {len(raw) - len(recs)} repeated records)")
if write:
    with open(write, "w") as fh:
        fh.writelines(json.dumps(r) + "\n" for r in recs)
skips = Counter()
for r in recs:
    if "skip" in r:
        skips[r["skip"]] += 1
    elif "skipped" in r:  # checkpoint line of the --graphs mode
        skips.update(r["skipped"])
allsrch = [r for r in recs if "worst" in r]
cert = [r for r in allsrch if r.get("mode", "exact") != "exact"]
srch = [r for r in allsrch if r.get("mode", "exact") == "exact"]
print(" ".join(args), f"{sum(skips.values()) + len(allsrch)} graphs:", dict(skips),
      f"searched {len(allsrch)} ({len(srch)} exact, {len(cert)} certified <= 1 + 1e-9 at every q, worst only bounded below)")
if cert:
    print(f"  certify-mode graphs: {[r['adj'] for r in cert]}, time {sum(r['secs'] for r in cert):.1f}s, "
          f"max {max(r['secs'] for r in cert):.1f}s")
if srch:
    qs = list(srch[0]["worst"])
    for q in qs:
        r = max(srch, key=lambda r: r["worst"][q])
        print(f"  q={q}: worst clique value {r['worst'][q]:.9f} on adj={r['adj']}")
    print("  leaves", sum(r["nleaf"] for r in srch), "LPs", sum(r["nlp"] for r in srch),
          f"time {sum(r['secs'] for r in srch):.1f}s, max per graph {max(r['secs'] for r in srch):.1f}s")
    near = [(r["adj"], q, e) for r in srch for q, e in r.get("exact_near_1", {}).items()]
    if near:
        print(f"  exact (Fractions) values of the worst rules within 1e-5 of 1: {len(near)}, all below 1:",
              all(e["below_1"] for _, _, e in near), ", smallest 1 - value:",
              min(float(e["one_minus_exact"]) for _, _, e in near))
viol = [r for r in recs if "violations" in r]
print("  VIOLATIONS:", len(viol))
for r in viol:
    print("   ", json.dumps(r))
