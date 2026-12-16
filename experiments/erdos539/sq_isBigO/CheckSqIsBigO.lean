import ErdosSwarm

/-!
# Checks for Erdős Problem 539, `variants.sq_isBigO`

The FC statement `erdos_539.variants.sq_isBigO` is restated token for token and proved from the
Results export. The intermediate bound `Nat.sqrt n ≤ h(n)` is checked at `n = 9`, and the
cofactor set of `{0, 1, 2, 4}` is computed. The axioms of the export are pinned.
-/

open Filter

open scoped Asymptotics Finset

namespace Erdos539

theorem erdos_539.variants.sq_isBigO' :
    (fun n : ℕ ↦ √n) =O[atTop] fun n ↦ (cofactorThreshold n : ℝ) :=
  ErdosSwarm.Results.erdos_539_variants_sq_isBigO

end Erdos539

/-- Every set of `9` natural numbers has at least `3` cofactors. -/
example : 3 ≤ Erdos539.cofactorThreshold 9 :=
  calc 3 = Nat.sqrt 9 := Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩
    _ ≤ Erdos539.cofactorThreshold 9 :=
      ErdosSwarm.Erdos539Lower.sqrt_le_cofactorThreshold (by norm_num)

/-- The cofactors of `{0, 1, 2, 4}` are `{0, 1, 2, 4}`: `4 ≤ 2 ^ 2`, as the injection predicts. -/
example : ErdosSwarm.Erdos539Lower.cofactors {0, 1, 2, 4} = {0, 1, 2, 4} := by decide

/-- info: 'ErdosSwarm.Results.erdos_539_variants_sq_isBigO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_539_variants_sq_isBigO
