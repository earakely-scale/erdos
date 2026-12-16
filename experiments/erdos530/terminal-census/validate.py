"""fastrefine.refine == refine_sim.refine (F in order, U, edges, origin tags) on random hosts and greedy Sidon targets."""
import os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'upper-marginal-sharp', 'terminal'))
sys.path.insert(0, HERE)
import refine_sim, fastrefine  # noqa: E402
from sidon import is_sidon  # noqa: E402

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
runs = 0
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 40):
    span = rng.choice([50, 80, 100])
    n = rng.randint(span // 4, span // 3 + 6)
    C = sorted(rng.sample(range(1, span + 1), n))
    for L in (3, 4, 5):
        for k in range(2):
            I = refine_sim.greedy_sidon(C, rng) if k else []
            assert is_sidon(I)
            U1, adj1, F1, E1, tags1, st1, nq1, or1 = refine_sim.refine(C, I, L)
            U2, adj2, F2, E2, or2, st2, nq2 = fastrefine.refine(C, I, L)
            assert F1 == F2 and U1 == U2 and E1 == E2 and nq1 == nq2, (C, I, L)
            assert all(or1[e] == or2[e] for e in E1), (C, I, L)
            runs += 1
print(f"validate: {runs} runs, fastrefine == refine_sim on every one (F order, U, E, origins)")
