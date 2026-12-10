import ErdosSwarm

/-! Checks for the subset-sum lower bound in Erdős problem 1179. -/

open Filter Finset

namespace Erdos1179

variable {G : Type*} [AddCommGroup G] [Fintype G]

example : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ A : Finset G, IsBalanced ε A → Fintype.card G ≤ 2 ^ A.card :=
  ErdosSwarm.Erdos1179.lower_bound

example {ε : ℝ} {A : Finset G} (hε : ε < 1) (hA : IsBalanced ε A) (g : G) :
    0 < repCount A g :=
  ErdosSwarm.Erdos1179.repCount_pos hε hA g

-- The two subsets of {1} represent the two residues modulo two exactly once each.
example : Fintype.card (ZMod 2) ≤ 2 ^ ({1} : Finset (ZMod 2)).card := by
  apply ErdosSwarm.Results.erdos_1179_variants_lower_bound (1 / 2) (by norm_num) (by norm_num)
  intro g
  have hpow : ({1} : Finset (ZMod 2)).powerset = {∅, {1}} := by decide
  have residues : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases residues g with rfl | rfl <;>
    norm_num [repCount, hpow, filter_insert, filter_singleton, ZMod.card]

end Erdos1179

/--
info: 'ErdosSwarm.Erdos1179.repCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1179.repCount_pos

/--
info: 'ErdosSwarm.Results.erdos_1179_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1179_variants_lower_bound
