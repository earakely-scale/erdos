"""Print the Lean module ErdosSwarm/Erdos530Gap93/Mid/L<n>.lean for one length n.

Usage: python3 -B mid_mkmod.py n > ErdosSwarm/Erdos530Gap93/Mid/L<n>.lean
Blocks of 25 centers, one `decide +kernel` per center; a one-center tail joins the block before it.
"""
import sys
n = int(sys.argv[1]); B = 25
base = max(n - 768, 0); cnt = n // 2 + 1 - base
blocks = [(s, min(B, cnt - s)) for s in range(0, cnt, B)]
if len(blocks) > 1 and blocks[-1][1] == 1:
    blocks[-2:] = [(blocks[-2][0], blocks[-2][1] + 1)]
L = []
L.append("import ErdosSwarm.Erdos530Gap93.MidReplay\n")
L.append(f"/-!\n# Edge rows at length {n} for Erdős #530\n\nThe {cnt} centers {base} through {n//2} are checked against their endpoint lists from\n`experiments/erdos530/plan-93/mid-ends.txt`, with one kernel reduction per center, in blocks of at most {max(l for _, l in blocks)}.\n-/\n")
L.append(f"namespace ErdosSwarm.Erdos530Gap93.Mid.L{n}\n\nopen MidReplay\n")
L.append(f"/-- The endpoint lists of the centers of length {n}, in increasing center order. -/")
L.append(f"def endpoints : List (List ℕ) := eval% (read {n}\n  (include_str \"../../../experiments/erdos530/plan-93/mid-ends.txt\")).getD []\n")
for s, l in blocks:
    L.append(f"private theorem block{s} : Checked {n} endpoints {s} {l} := by\n  intro j; fin_cases j <;> decide +kernel")
L.append("")
L.append(f"/-- Every edge shift of every center of length {n} has a row witness. -/")
L.append(f"theorem lengthRows : EdgeCenters.LengthRows {n} := by")
L.append(f"  refine lengthRows_of_passes (ends := endpoints) (by decide) (by decide) fun k hk => ?_")
for s, l in blocks[:-1]:
    L.append(f"  by_cases h : k < {s + l}")
    L.append(f"  · exact passes_of_checked block{s} (by omega) (by omega)")
s, l = blocks[-1]
L.append(f"  exact passes_of_checked block{s} (by omega) (by omega)")
L.append(f"\nend ErdosSwarm.Erdos530Gap93.Mid.L{n}")
print("\n".join(L))
