import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos308Small`

FC `308.lean`, `erdos_308.variants.all_N` (research open), restated token for token with
`N ≤ 59` added, three of the exact intervals, and the axioms pinned.
-/

namespace Erdos308

example : ∀ N ≥ 1, N ≤ 59 → ∃ m, representable N = Set.Icc 1 m :=
  ErdosSwarm.Erdos308Small.erdos_308_all_N_le_59

example : representable 5 = Set.Icc 1 1 := ErdosSwarm.Erdos308Small.representable_5

example : representable 23 = Set.Icc 1 2 := ErdosSwarm.Erdos308Small.representable_23

example : representable 59 = Set.Icc 1 3 := ErdosSwarm.Erdos308Small.representable_59

/-- info: 'ErdosSwarm.Erdos308Small.erdos_308_all_N_le_59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos308Small.erdos_308_all_N_le_59

end Erdos308
