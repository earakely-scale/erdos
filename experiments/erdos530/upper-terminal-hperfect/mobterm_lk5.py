"""MOBTERM_LK5: stored triples cannot be produced in time to help rule 4 on X.  Run python3 -IB mobterm_lk5.py.

Imports mobterm, mobterm_lk, mobterm_lk3, mobterm_lk4 and reach_fastrefine unchanged.

Part A (exact, on the source of reach_fastrefine.refine): add_triple is called at exactly one place, inside
the `if el5:` branch of the main loop, and that loop tests el1, el2, el3, el4, el5 in this order, each
branch ending in `continue`.  So a triple is stored only at a query made while el4 is empty.

Part B (exact, dynamic): on random small hosts, refine is traced (sys.settrace, no edit to the module) and at
every call of add_triple the script checks that el4 is empty and that every pair has < T4 active four-sets.

Part C (exact, on X = ep2.embed_mobius(11,11,9,5,5,30,5)): the pairs of X lying in >= T4(11) four-sets on X
that contain no edge of the induced four-relation graph G[X] are counted (347, as in MOBTERM_LK4 §1).
By Parts A/B such a pair is in el4 before the first triple exists (MOBTERM_LK5 §1), so L = 11 fails.
"""
import ast
import inspect
import random
import resource
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))   # python3 -I leaves the script folder off sys.path
import mobterm
import mobterm_lk
import mobterm_lk3
import mobterm_lk4
import reach_fastrefine

K = 11
L = 11


def part_a():
    src = inspect.getsource(reach_fastrefine.refine)
    tree = ast.parse(src)
    fn = tree.body[0]
    calls = [n for n in ast.walk(fn) if isinstance(n, ast.Call)
             and isinstance(n.func, ast.Name) and n.func.id == "add_triple"]
    assert len(calls) == 1, "add_triple must have exactly one call site"
    loops = [n for n in fn.body if isinstance(n, ast.While)]
    assert len(loops) == 1
    body = loops[0].body
    assert isinstance(body[0], ast.AugAssign)                 # steps += 1
    ifs = body[1:6]
    names = [i.test.id for i in ifs if isinstance(i, ast.If) and isinstance(i.test, ast.Name)]
    assert names == ["el1", "el2", "el3", "el4", "el5"], names
    for i in ifs:
        assert not i.orelse and isinstance(i.body[-1], ast.Continue)
    assert isinstance(body[6], ast.Break) and len(body) == 7
    inside = [n for n in ast.walk(ifs[4]) if n in calls]
    assert inside == calls, "the add_triple call is not inside the el5 branch"
    # el4 is filled only from pair_q at the start; pair_q only ever decreases (kill), so it never grows back
    adds = [n for n in ast.walk(fn) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
            and isinstance(n.func.value, ast.Name) and n.func.value.id == "el4" and n.func.attr == "add"]
    assert not adds, "el4 gains members after initialisation"
    incs = [n for n in ast.walk(fn) if isinstance(n, ast.AugAssign) and isinstance(n.op, ast.Add)
            and isinstance(n.target, ast.Subscript) and isinstance(n.target.value, ast.Name)
            and n.target.value.id == "pair_q"]
    assert not incs, "pair_q increases somewhere"
    print("Part A: refine stores triples at exactly 1 call site, inside the el5 branch, reached only when "
          "el1..el4 are empty; el4 never gains members and pair_q never increases", flush=True)


def part_b(trials=200, seed=530):
    rng = random.Random(seed)
    stats = Counter()

    def tracer(frame, event, arg):
        if event == "call" and frame.f_code.co_name == "add_triple":
            up = frame.f_back.f_locals
            assert not up["el4"], "add_triple called while el4 is non-empty"
            T4 = up["T4"]
            assert all(c < T4 for c in up["pair_q"].values()), "a pair has >= T4 active four-sets"
            stats["add_triple calls"] += 1
        return None

    for _ in range(trials):
        n = rng.randint(25, 45)
        C = sorted(rng.sample(range(1, 3 * n // 2), n))       # dense, so rule 5 fires often
        I = [c for c in C if rng.random() < 0.6]
        Lv = rng.choice((3, 4, 5))
        table = "ordinary"
        sys.settrace(tracer)
        try:
            reach_fastrefine.refine(C, I, Lv, check=False, table=table)
        finally:
            sys.settrace(None)
        stats["hosts"] += 1
    assert stats["add_triple calls"] > 1000, stats
    print(f"Part B: {stats['hosts']} random hosts, {stats['add_triple calls']} add_triple calls traced; "
          f"at every one el4 was empty and every pair had < T4 active four-sets", flush=True)


def part_c():
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = lengths[1]
    assert len(sites) == 2473 and sums_used == [0, 5] and D == 191
    X = set(sites)
    E = mobterm_lk4.induced_edges(sites, 5, D)
    assert E == {frozenset((a, b)) for a in X for b in X if a < b and mobterm.relation(a, b, 5, D)}
    assert len(E) == 2583
    sums, diffs = mobterm_lk.site_counts(sites)
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    assert (T2, T3, T4, T5) == (22, 968, 1936, 1362944)
    cand = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)
    bad = {}
    for a, b in cand:
        free = mobterm_lk3.edge_free_pair_load(sites, E, a, b)
        if free >= T4:
            bad[(a, b)] = free
    top = max(bad, key=lambda p: (bad[p], p))
    assert len(bad) == 347 and top == (18808, 20527) and bad[top] == T4 - 1 + 325
    print(f"Part C: L={L}, T4={T4}: {len(cand)} pairs of X in >= T4 four-sets on X; {len(bad)} of them in "
          f">= T4 four-sets on X with no edge of G[X] (|E(G[X])|={len(E)}); fewest {min(bad.values())}, "
          f"most {bad[top]} at {{{top[0]},{top[1]}}}", flush=True)
    print(f"  each such pair is in el4 at every step before the first triple is stored, so no rule-5 "
          f"query (hence no stored triple) happens while X survives with final graph G[X]", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    part_a()
    part_b()
    part_c()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
