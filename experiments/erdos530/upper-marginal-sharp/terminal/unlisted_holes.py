"""terminal/NOTES.md §5: the imperfect terminal graphs without a listed obstruction (no induced C5, C7, C9 or C7bar).
Replays refine_sim.py's hosts and targets (same seed 530, same order of random draws) at L = 5, 6, which cover every
*unlisted* imperfect run (at L = 4 only 40 of [1,80] has imperfect runs, three, all with a listed obstruction), and prints, for each such run, the shortest odd hole of each atom outside 𝒢 and one hole.
Run: python3 unlisted_holes.py > unlisted_holes.log   (standard library only, about 6 minutes; exits 1 on failure)."""
import os, random, sys
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import refine_sim as R

rng = random.Random(530)
hosts = []
for n, span in ((40, 80), (60, 150), (80, 240), (100, 400)):
    C = sorted(rng.sample(range(1, span + 1), n)); hosts.append((f"random {n} of [1,{span}]", C, span))
hosts.append(("interval [1,50]", list(range(1, 51)), 50))
found = 0
for name, C, span in hosts:
    targets = [[]] + [sorted(R.greedy_sidon(C, rng)) for _ in range(6)]
    for L in (5, 6):
        for ti, I in enumerate(targets):
            U, adj, F, E, tg, steps, nq, origin = R.refine(C, I, L)
            cen = R.census(U, adj)
            kinds, bad = R.in_class_G(U, adj)
            imp = bool(bad or kinds['C5'] or kinds['C7'])
            lst = bool(any(cen[f'C{k}'] for k in (5, 7, 9)) or cen['C7bar'])
            if imp and not lst:
                found += 1
                for A in bad:
                    As = set(A); sub = {v: adj[v] & As for v in As}
                    k = next((k for k in range(11, len(As) + 1, 2) if R.chordless_cycles(As, sub, k)), None)
                    assert k is not None    # no C5/C7/C9 anywhere, and atom_ok rejected A for an odd hole or antihole
                    cyc = sorted(next(iter(R.chordless_cycles(As, sub, k))))
                    print(f"{name}, L = {L}, target {ti} (I = {I}): atom outside 𝒢 with {len(As)} vertices, "
                          f"shortest odd hole C{k} on {cyc}", flush=True)
print(f"{found} imperfect runs without a listed obstruction")
print("ALL CHECKS PASSED")
