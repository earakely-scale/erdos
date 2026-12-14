import ErdosSwarm

/-! Checks the general sum coloring, its bounds for two middle Johnson graphs, and its axioms. -/

open Finset SimpleGraph
open ErdosSwarm.Erdos835SumColoring

example (n k : ℕ) (hn : 0 < n) {s t : {s : Finset (Fin n) // #s = k}}
    (h : J(n, k).Adj s t) :
    (∑ i ∈ s.val, (i : ℕ)) % n ≠ (∑ i ∈ t.val, (i : ℕ)) % n :=
  sum_mod_ne n k hn h

example (n k : ℕ) (hn : 0 < n) : J(n, k).Colorable n := colorable n k hn

example (k : ℕ) (hk : 0 < k) : J(2 * k, k).chromaticNumber ≤ ((2 * k : ℕ) : ℕ∞) :=
  chromaticNumber_le k hk

example : J(8, 4).Colorable 8 := colorable 8 4 (by decide)
example : J(12, 6).Colorable 12 := colorable 12 6 (by decide)
example : J(8, 4).chromaticNumber ≤ 8 := chromaticNumber_le 4 (by decide)

/--
info: 'ErdosSwarm.Erdos835SumColoring.colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos835SumColoring.colorable

/--
info: 'ErdosSwarm.Erdos835SumColoring.chromaticNumber_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos835SumColoring.chromaticNumber_le
