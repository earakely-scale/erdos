"""terminal/NOTES.md §5: Hypothesis H is false for the five-rule refinement itself.
Construction and reproducer by cx-brisk-tern (thread of t-847ae0609d, entry 40355). The paper's
lexicographic refinement with the ordinary thresholds L, L, L^2, L^2, L^3 (refine_sim.refine), run on a
host C with M = max(C) = L^16, returns
  * the 5-wheel W5 plus 721 isolated sites at L = 6 (727 sites), and
  * the 7-antihole C7bar plus 701 isolated sites at L = 5 (708 sites),
with F empty, U = C, and every edge inserted by rule 4 "No" (a heavy pair). Each run is done for
the empty target and for the nonempty Sidon target I = the helper sites x (asserted Sidon).
Scope (review 40494): under Lean's Thresholds.final (rule 4 needs 16L^2 active four-sets per pair) both
hosts stop at once with empty graphs (pair loads 36, 25 < 576, 400); see terminal/NOTES.md §3.
Run: python3 h_counterexample.py > h_counterexample.log   (standard library only; exits 1 on failure)."""
import os, sys
from itertools import combinations
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from refine_sim import refine


def is_sidon(S):
    sums = {}
    for i, a in enumerate(S):
        for b in S[i:]:
            if a + b in sums and sums[a + b] != (a, b):
                return False
            sums[a + b] = (a, b)
    return True


def build(h, edges, L):
    """cx-brisk-tern's host: core 2^i, plus L^2 helper rows {x, x + b - a} per wanted edge {a, b}."""
    core = [2 ** i for i in range(h)]
    want = {frozenset((core[i], core[j])) for i, j in edges}
    C, I = set(core) | {L ** 16}, []
    N, B = len(edges) * L ** 2, 2 * max(core) + 1
    for a, b in sorted(sorted(e) for e in want):
        for _ in range(L ** 2):
            t = len(I) + 1
            x = B * ((2 * N * N + 1) * t + t * t)   # high digits T_t = (2N^2+1)t + t^2 are Sidon
            I.append(x)
            C.update((x, x + b - a))
    return core, want, C, I


wheel = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
anti = [(i, j) for i, j in combinations(range(7), 2) if j - i not in (1, 6)]
for name, h, edges, L, isolates in (("W5", 6, wheel, 6, 721), ("C7bar", 7, anti, 5, 701)):
    core, want, C, I = build(h, edges, L)
    assert min(C) == 1 and max(C) == L ** 16 and len(C) == h + isolates
    assert is_sidon(sorted(I))
    for tname, target in (("empty", []), ("helper sites", I)):
        U, adj, F, E, tags, *_ = refine(C, target, L)
        assert U == C and not F and E == want and tags == {'4no': len(edges)}, (name, tname)
        assert max(len(adj[v]) for v in U) < L
        iso = [v for v in U if not adj[v]]
        assert len(iso) == isolates and set(U) - set(iso) == set(core)
        degs = sorted(len(adj[v]) for v in core)
        print(f"{name}: L = {L}, M = L^16 = {L ** 16}, |C| = |U| = {len(U)}, F = {{}}, target {tname} "
              f"(|I| = {len(target)}), core degrees {degs}, {len(edges)} edges all rule 4 'No', "
              f"{len(iso)} isolated sites: OK", flush=True)
print("ALL CHECKS PASSED")
