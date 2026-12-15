#!/usr/bin/env python3
"""Exact (Fractions) values near 1 for records written before cmax_search.py recorded them.

usage: exact_recheck.py OUT.jsonl RESULTS.jsonl...
Reruns the search on every searched graph whose worst value at some q is above 1 - NEAR and whose
record has no "exact_near_1", and appends the new full record (with "exact_near_1") to OUT.jsonl.
The search is deterministic, so the new worst values must equal the old ones; this is checked.
Resumable: graphs already in OUT.jsonl are skipped."""
import json, os, sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cmax_search as C

out = sys.argv[1]
done = set()
if os.path.exists(out):
    done = {tuple(json.loads(l)["adj"]) for l in open(out)}
todo = []
for p in sys.argv[2:]:
    for l in open(p):
        r = json.loads(l)
        if "worst" in r and "exact_near_1" not in r and max(r["worst"].values()) > 1 - C.NEAR \
                and tuple(r["adj"]) not in done:
            todo.append(r)
print(f"{len(todo)} graphs to recheck", flush=True)
with open(out, "a") as fh:
    for r in todo:
        qs = [Fr(q) for q in r["worst"]]
        new = C.search_record(tuple(r["adj"]), qs, print)
        diff = max(abs(new["worst"][q] - r["worst"][q]) for q in r["worst"])
        if diff > 1e-12:
            raise SystemExit(f"rerun differs on {r['adj']}: {diff}")
        fh.write(json.dumps(new) + "\n")
        fh.flush()
        print(r["adj"], json.dumps(new.get("exact_near_1")), flush=True)
