import ErdosSwarm

/-!
# Checks for Erdős Problem 798, `variants.lower_bound`

The FC statement `erdos_798.variants.lower_bound` is restated token for token and proved from the
Results export. As an instance of the integer bound `n² ≤ 169 t(n)³`, at least `4` points are
needed to cover `[1, 100]²`. The axioms of the export are pinned.
-/

namespace Erdos798

open Filter Asymptotics

theorem erdos_798.variants.lower_bound' :
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) =O[atTop] (fun n : ℕ => (t n : ℝ)) :=
  ErdosSwarm.Results.erdos_798_variants_lower_bound

/-- At least `4` points are needed for `[1, 100]²`: `100² = 10000 > 169 · 3³`. -/
example : 4 ≤ t 100 := by
  have h := ErdosSwarm.Erdos798Lower.sq_le_t_cube (n := 100) (by norm_num)
  by_contra hlt
  have h3 : t 100 ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

end Erdos798

/-- info: 'ErdosSwarm.Results.erdos_798_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_798_variants_lower_bound
