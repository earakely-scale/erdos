"""D3 on #530 terminal graphs (t-f7dba97991): vertices of degree >= 3 outside complete connected components.

Deleting D3 leaves complete components and components of maximum degree <= 2 (paths and cycles), so an h-perfect graph;
every row checks this directly.  For each edge incident to D3 the first insertion is read from the refinement's origin
tag: heavy pair ('2no' = rule 2 No, '4no' = rule 4 No) or record pair ('3yes' = rule 3 Yes, '4yes' = rule 4 Yes).

Record edges are typed by the recorded pair that inserted them.  For ('4yes', P) that pair is P itself.  For ('3yes', v)
the inserting pair is {r, v}, where r is the rule-5 Yes record that stored the triple {v, a, b}.  The tag does not keep
r, so the runner lists every r recorded before v with {r, v, a, b} an additive quadruple.  The type is reported when there
is exactly one candidate.  Otherwise the edge is counted as ambiguous.  A record edge is sum type when r + v = a + b
(x + y = a + b for P = {x, y}) and difference type when |r - v| = b - a.  Independently, 'wit2' counts record edges whose
pair {a, b} has both a sum witness and a difference witness among the pairs of the final record F (each is unique, since
F is a Sidon set).  Such an edge is explained by two recorded pairs under (T5).  The inserting pair still fixes its type.

Inputs: the 16 canonical targets of run_census.py (Singer, Bose-Chowla, greedy draws 0 and 1, seed 530) and the saved
odd-hole hits of reach_search.py (reach_<M>.jsonl, event "hit": target, chain seed), and the trials of adversarial.py
(adversarial_<M>.jsonl) whose saved graphs have a vertex of degree >= 3.  Stages: the second reduction at the
chain's L1 = ceil(m^(1/4)), and the final refinement of C2 at the chain's L = ceil(m^(1/8)) and at free L = 4, 5, 6.
The stages are chain.stages itself.  Its refine call is wrapped only to keep the second reduction's origin tags.

  python3 -IB d3.py controls                       # synthetic controls + the published C7 witness
  python3 -IB d3.py canonical 1000 [--target singer]   # JSONL rows on stdout
  python3 -IB d3.py reach reach_500.jsonl [--hit K]    # rows for saved odd-hole hits
  python3 -IB d3.py adversarial adversarial_1000.jsonl  # trials of adversarial.py with a saved degree-3 vertex
  python3 -IB d3.py table d3_*.jsonl               # markdown table
"""
import argparse
import hashlib
import json
import math
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import census  # noqa: E402
import chain  # noqa: E402
import fastrefine  # noqa: E402
import sidon  # noqa: E402
from run_census import selected_targets  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")

FREE = (4, 5, 6)
ORIGIN_KEYS = ("2no", "4no", "3yes-sum", "3yes-diff", "3yes-amb", "4yes-sum", "4yes-diff")


def complete_vertices(U, adj):
    out = set()
    for comp in census.components(set(U), adj):
        if all(len(adj[v]) == len(comp) - 1 for v in comp):
            out.update(comp)
    return out


def d3_set(U, adj):
    done = complete_vertices(U, adj)
    return sorted(v for v in U if len(adj[v]) >= 3 and v not in done)


def check_deletion(U, adj, D):
    """deleting D leaves components that are complete or have maximum degree <= 2"""
    rest = set(U) - set(D)
    sub = {v: adj[v] & rest for v in rest}
    for comp in census.components(rest, sub):
        complete = all(len(sub[v]) == len(comp) - 1 for v in comp)
        assert complete or max(len(sub[v]) for v in comp) <= 2, comp
    return True


def classify(e, tag, F):
    """origin class of edge e = {a, b} from its first-insertion tag; F is the record list in order"""
    a, b = sorted(e)
    if tag in ("2no", "4no"):
        return tag
    kind, w = tag
    if kind == "4yes":
        x, y = w
        if x + y == a + b:
            return "4yes-sum"
        assert abs(x - y) == b - a, (e, tag)
        return "4yes-diff"
    assert kind == "3yes", tag
    v = w
    before = set(F[:F.index(v)])
    cands = []
    if a + b - v in before:
        cands.append("sum")
    for r in (v + (b - a), v - (b - a)):
        if r in before:
            cands.append("diff")
    assert cands, ("no rule-5 record explains", e, tag)
    return f"3yes-{cands[0]}" if len(cands) == 1 else "3yes-amb"


def witnesses(e, F):
    a, b = sorted(e)
    Fs = sorted(F)
    s = sum(1 for i, x in enumerate(Fs) for y in Fs[i + 1:] if x + y == a + b)
    d = sum(1 for i, x in enumerate(Fs) for y in Fs[i + 1:] if y - x == b - a)
    assert s <= 1 and d <= 1  # F is Sidon
    return s + d


def row(U, adj, E, origin, F, **head):
    U = set(U)
    assert {frozenset((a, b)) for a in U for b in adj[a]} == set(E)
    D = d3_set(U, adj)
    check_deletion(U, adj, D)
    Ds = set(D)
    inc = [e for e in E if e & Ds]
    o_all = Counter(classify(e, origin[e], F) for e in E)
    o_inc = Counter(classify(e, origin[e], F) for e in inc)
    wit2 = sum(1 for e in inc if origin[e] not in ("2no", "4no") and witnesses(e, F) == 2)
    wit2_all = sum(1 for e in E if origin[e] not in ("2no", "4no") and witnesses(e, F) == 2)
    for k in o_inc:
        assert k in ORIGIN_KEYS, k
    M = head["M"]
    return dict(head, U=len(U), E=len(E), maxdeg=max((len(adj[v]) for v in U), default=0), D3=len(D),
                D3_over_sqrtM=round(len(D) / math.sqrt(M), 6), D3_vertices=D, E_inc=len(inc),
                origin_inc={k: o_inc[k] for k in ORIGIN_KEYS if o_inc[k]}, wit2_inc=wit2,
                origin_all={k: o_all[k] for k in ORIGIN_KEYS if o_all[k]}, wit2_all=wit2_all, deletion_ok=True)


def chain_rows(M, I, seed, head):
    """second reduction at the chain's L1, then the final refinement at the chain's L and at free L = 4, 5, 6"""
    calls = []
    inner = chain.refine

    def keep(*args, **kw):
        out = inner(*args, **kw)
        calls.append(out)
        return out

    chain.refine = keep
    try:
        s = chain.stages(M, I, seed=seed)
    finally:
        chain.refine = inner
    assert len(calls) == 1
    U1, adj1, F1, E1, origin1, _, _ = calls[0]
    assert sorted(U1) == s["U1"] and E1 == s["E1"] and F1 == s["F1"]
    Lc = math.ceil(math.sqrt(M) ** 0.125)
    out = [row(U1, adj1, E1, origin1, F1, **head, stage="second", L=s["L1"], chainL=True)]
    for L in sorted({Lc, *FREE}):
        U, adj, F, E, origin, _, _ = fastrefine.refine(s["C2"], I, L)
        out.append(row(U, adj, E, origin, F, **head, stage="final", L=L, chainL=(L == Lc)))
    return s, out


def sha12(I):
    """first 12 hex digits of SHA-256 of the sorted entries joined by commas, as in run_census.py's input records"""
    return hashlib.sha256(','.join(map(str, sorted(I))).encode('ascii')).hexdigest()[:12]


def canonical(M, target):
    for name, draw, I in selected_targets(M, target, None):
        assert sidon.is_sidon(I)
        head = dict(M=M, input="canonical", target=name, draw=draw, seed=530, I=len(I), sha256_12=sha12(I))
        _, rows = chain_rows(M, I, 530, head)
        for r in rows:
            print(json.dumps(r, sort_keys=True), flush=True)


def reach_hits(path):
    out, seen = [], set()
    with open(path) as f:
        for line in f:
            r = json.loads(line)
            if r["event"] != "hit":
                continue
            key = (r["M"], tuple(r["target"]), r["chain_seed"])
            if key in seen:
                continue
            seen.add(key)
            out.append(r)
    return out


def reach(path, only=None):
    for k, hit in enumerate(reach_hits(path)):
        if only is not None and k != only:
            continue
        M, I = hit["M"], hit["target"]
        assert sidon.is_sidon(I)
        head = dict(M=M, input="reach", target=f"{os.path.basename(path)} restart {hit['restart']} step {hit['step']}",
                    draw=k, seed=hit["chain_seed"], I=len(I), sha256_12=sha12(I))
        s, rows = chain_rows(M, I, hit["chain_seed"], head)
        assert s["T"] == hit["T"]
        # the saved odd holes reappear with the same induced edges in the second-stage graph
        U1 = set(s["U1"])
        E1 = {tuple(sorted(e)) for e in s["E1"]}
        for cert in hit["certificates"]["second"]["odd_holes"]:
            H = cert["vertices"]
            assert set(H) <= U1
            got = sorted([a, b] for a, b in E1 if a in H and b in H)
            assert got == sorted(cert["induced_edges"]), (got, cert)
        for r in rows:
            print(json.dumps(r, sort_keys=True), flush=True)


def adversarial(paths, replay_all=False):
    """trials of adversarial.py logs: replay those whose saved graphs have a vertex of degree >= 3 (D3 > 0 needs one);
    every other trial has D3 = 0 in all six graphs by its saved maximum degree"""
    total = replayed = 0
    for path in paths:
        with open(path) as f:
            for k, line in enumerate(f):
                tgt = json.loads(line)
                M, I = tgt["M"], tgt["target"]
                for trial in tgt["trials"]:
                    total += 1
                    if not replay_all and max(g["delta"] for g in trial["graphs"]) < 3:
                        continue
                    replayed += 1
                    assert sidon.is_sidon(I)
                    head = dict(M=M, input="adversarial", target=f"{os.path.basename(path)} {tgt['family']}",
                                draw=k, seed=trial["seed"], I=len(I), sha256_12=sha12(I))
                    s, rows = chain_rows(M, I, trial["seed"], head)
                    assert s["T"] == trial["T"] and len(s["C2"]) == trial["C2"]
                    saved = {(g["stage"], g["L"]): (g["n"], g["e"], g["delta"]) for g in trial["graphs"]}
                    for r in rows:
                        assert saved[(r["stage"], r["L"])] == (r["U"], r["E"], r["maxdeg"]), (r, saved)
                        print(json.dumps(r, sort_keys=True), flush=True)
    print(f"# adversarial: {total} trials, {replayed} replayed (saved maximum degree >= 3); "
          f"the other {total - replayed} have saved maximum degree <= 2 in all six graphs, so D3 = 0 there",
          file=sys.stderr)


def controls():
    def graph(n_edges):
        adj = {}
        for a, b in n_edges:
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
        return adj

    def cyc(vs):
        return list(zip(vs, vs[1:] + vs[:1]))

    K = lambda vs: [(a, b) for i, a in enumerate(vs) for b in vs[i + 1:]]  # noqa: E731
    cases = [
        ("K4", K([1, 2, 3, 4]), 0),
        ("K5 + K4", K([1, 2, 3, 4, 5]) + K([11, 12, 13, 14]), 0),
        ("claw K1,3", [(0, 1), (0, 2), (0, 3)], 1),
        ("C5", cyc([1, 2, 3, 4, 5]), 0),
        ("C7", cyc(list(range(7))), 0),
        ("W5 (hub + C5)", cyc([1, 2, 3, 4, 5]) + [(0, i) for i in range(1, 6)], 6),
        ("K4 + pendant", K([1, 2, 3, 4]) + [(4, 5)], 4),
        ("C7-bar", [(i, j) for i in range(7) for j in range(i + 1, 7) if (j - i) % 7 not in (1, 6)], 7),
    ]
    for name, edges, want in cases:
        adj = graph(edges)
        D = d3_set(set(adj), adj)
        check_deletion(set(adj), adj, D)
        assert len(D) == want, (name, D)
        print(f"control {name}: n={len(adj)} e={len(edges)} D3={len(D)} {D}  (expected {want}) ok")
    # the published C7 witness (NOTES "Local search", reach_500.jsonl Singer restart, evaluation 188)
    hit = next(h for h in reach_hits(os.path.join(HERE, "reach_500.jsonl")) if h["restart"] == 0 and h["step"] == 188)
    calls = []
    inner = chain.refine
    chain.refine = lambda *a, **k: calls.append(inner(*a, **k)) or calls[-1]
    try:
        s = chain.stages(500, hit["target"], seed=hit["chain_seed"])
    finally:
        chain.refine = inner
    U1, adj1, F1, E1, origin1, _, _ = calls[0]
    H = [485, 489, 493, 497, 487, 491, 495]
    cyc_edges = [frozenset(p) for p in cyc(H)]
    assert all(e in E1 for e in cyc_edges)
    assert {frozenset((a, b)) for a in H for b in adj1[a] if b in H} == set(cyc_edges)
    tags = Counter((origin1[e][0], tuple(origin1[e][1]), classify(e, origin1[e], F1)) for e in cyc_edges)
    assert tags == Counter({("4yes", (21, 25), "4yes-diff"): 5, ("4yes", (316, 326), "4yes-diff"): 2}), tags
    D = d3_set(set(U1), adj1)
    print(f"C7 witness M=500 seed {hit['chain_seed']}: second stage L1={s['L1']} |U|={len(U1)} |E|={len(E1)} "
          f"cycle {'-'.join(map(str, H))} origins {dict(tags)} D3={len(D)} ok")


def crosscheck(pairs):
    """the canonical rows' (|U|, |E|, max degree) equal the accepted census logs' (n, e, maxdeg)"""
    for d3_path, census_path in pairs:
        cen = {}
        for line in open(census_path):
            if line.startswith('{'):
                r = json.loads(line)
                cen[(r["target"], r["stage"], r["L"])] = (r["n"], r["e"], r["maxdeg"])
        n = 0
        for line in open(d3_path):
            r = json.loads(line)
            key = (r["target"], r["stage"], r["L"])
            assert cen[key] == (r["U"], r["E"], r["maxdeg"]), (key, cen[key])
            n += 1
        print(f"{os.path.basename(d3_path)}: all {n} rows match {os.path.basename(census_path)} (n, e, maxdeg)")


def table(paths):
    rows = [json.loads(line) for p in paths for line in open(p) if line.strip()]
    print("| M | input | target / draw | seed | stage | L | chain L | \\|U\\| | \\|E\\| | Δ | D3 | D3/√M | "
          "edges at D3 | 2no | 4no | 3yes sum | 3yes diff | 3yes amb | 4yes sum | 4yes diff | 2 witnesses |")
    print("|---:|---|---|---:|---|---:|---|" + "---:|" * 14)
    tot = Counter()
    for r in rows:
        o = r["origin_inc"]
        draw = "" if r["draw"] is None else f" #{r['draw']}"
        print(f"| {r['M']} | {r['input']} | {r['target']}{draw} "
              f"| {r['seed']} | {r['stage']} | {r['L']} | {'yes' if r['chainL'] else ''} | {r['U']} | {r['E']} | "
              f"{r['maxdeg']} | {r['D3']} | {r['D3_over_sqrtM']:.4f} | {r['E_inc']} | "
              + " | ".join(str(o.get(k, 0)) for k in ORIGIN_KEYS) + f" | {r['wit2_inc']} |")
        tot["rows"] += 1
        tot["D3>0"] += r["D3"] > 0
        tot["E_inc"] += r["E_inc"]
        for k in ORIGIN_KEYS:
            tot[k] += o.get(k, 0)
        tot["wit2"] += r["wit2_inc"]
    print()
    print("| input | M | stage | L | graphs | D3 > 0 | max D3 | max D3/√M | edges at D3 | 2no | 4no | 3yes sum | "
          "3yes diff | 3yes amb | 4yes sum | 4yes diff | 2 witnesses |")
    print("|---|---|---|---:|" + "---:|" * 13)
    groups = {}
    for r in rows:
        key = (r["input"], r["M"] if r["input"] == "canonical" else 0, r["stage"], r["L"])
        groups.setdefault(key, []).append(r)
    for (inp, _, stage, L), rs in groups.items():
        Ms = sorted({r["M"] for r in rs})
        Mtxt = f"{Ms[0]}" if len(Ms) == 1 else f"{Ms[0]}–{Ms[-1]}"
        o = Counter()
        for r in rs:
            o.update(r["origin_inc"])
        print(f"| {inp} | {Mtxt} | {stage} | {L} | {len(rs)} | {sum(r['D3'] > 0 for r in rs)} | "
              f"{max(r['D3'] for r in rs)} | {max(r['D3_over_sqrtM'] for r in rs):.4f} | {sum(r['E_inc'] for r in rs)} | "
              + " | ".join(str(o.get(k, 0)) for k in ORIGIN_KEYS) + f" | {sum(r['wit2_inc'] for r in rs)} |")
    print()
    print("Totals: " + ", ".join(f"{k} {v}" for k, v in tot.items()))
    best = max(rows, key=lambda r: (r["D3_over_sqrtM"], r["M"]))
    print(f"Largest D3/√M: {best['D3']}/√{best['M']} = {best['D3_over_sqrtM']:.4f} "
          f"({best['input']} {best['target']}, {best['stage']} L={best['L']})")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("controls")
    c = sub.add_parser("canonical")
    c.add_argument("M", type=int)
    c.add_argument("--target", choices=("singer", "bose", "greedy0", "greedy1"))
    r = sub.add_parser("reach")
    r.add_argument("path")
    r.add_argument("--hit", type=int, help="zero-based index among the distinct hits of the file")
    v = sub.add_parser("adversarial")
    v.add_argument("paths", nargs="+")
    v.add_argument("--all", action="store_true", help="replay every trial, not only those with saved degree >= 3")
    x = sub.add_parser("crosscheck")
    x.add_argument("paths", nargs="+", help="d3_<M>.jsonl census_<M>.log [...]")
    t = sub.add_parser("table")
    t.add_argument("paths", nargs="+")
    a = ap.parse_args()
    if a.cmd == "controls":
        controls()
    elif a.cmd == "canonical":
        canonical(a.M, a.target)
    elif a.cmd == "reach":
        reach(a.path, a.hit)
    elif a.cmd == "crosscheck":
        crosscheck(zip(a.paths[::2], a.paths[1::2], strict=True))
    elif a.cmd == "adversarial":
        adversarial(a.paths, a.all)
    else:
        table(a.paths)


if __name__ == "__main__":
    main()
