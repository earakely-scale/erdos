"""Count the distinct charge vectors (integer products G a) that check.py needs per centre, R = 32.

Run from this folder: python3 -I count_vectors.py check.py 0 1 2 5 10 20 40 60 80 100 120 150 200 250 300 350 384
"""
import sys
from runpy import run_path
mod = run_path(sys.argv[1], run_name="not_main")
Grid = mod["Grid"]
g = Grid(32)
calls = [0]
orig = Grid.required_scores
def counted(self, a, cost):
    calls[0] += 1
    return orig(self, a, cost)
Grid.required_scores = counted
tot_b = tot_v = 0
for i in [int(x) for x in sys.argv[2:]]:
    calls[0] = 0
    b = g.check_center(i)
    tot_b += b; tot_v += calls[0]
    print(f"centre {i}: blocks {b}, products {calls[0]}", flush=True)
print("total blocks", tot_b, "total products", tot_v)
