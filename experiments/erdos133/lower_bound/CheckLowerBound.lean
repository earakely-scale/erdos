import ErdosSwarm

/-!
Fixture for Erdős #133, `variants.lower_bound`: `f(n) ≥ (1 - o(1))√n`, where `f n` is the least
maximum degree of a triangle-free graph on `n` vertices with diameter `2`. Run from the repository
root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos133.erdos_133.variants.lower_bound :=
  ErdosSwarm.Results.erdos_133_variants_lower_bound

example : type_of% @_root_.Erdos133.erdos_133.variants.lower_bound :=
  ErdosSwarm.Erdos133.lower_bound

open Filter Asymptotics SimpleGraph

namespace Erdos133

-- the FC statement, token for token (FC 133.lean:83-84, inside `namespace Erdos133`)
example : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n :=
  ErdosSwarm.Results.erdos_133_variants_lower_bound

end Erdos133

open ErdosSwarm.Erdos133

-- the star graph on 5 vertices is triangle-free with diameter 2, and the Moore bound holds for it
example : (starGraph (0 : Fin 5)).CliqueFree 3 := star_cliqueFree_three 5
example : (starGraph (0 : Fin 5)).diam = 2 := star_diam_eq_two (by norm_num)
example : 5 ≤ 1 + 4 + 4 * 4 := by
  classical
  exact card_le_of_diam_eq_two (starGraph (0 : Fin 5)) (star_diam_eq_two (by norm_num)) fun v => by
    have := (starGraph (0 : Fin 5)).degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    convert Nat.le_sub_one_of_lt this

-- ten vertices force `f 10 ≥ 3` (since `1 + 2 + 2 * 2 < 10`), and the star graph gives `f 10 ≤ 9`
example : 3 ≤ Erdos133.f 10 := by
  have h := card_le_f (n := 10) (by norm_num)
  by_contra hf
  have h2 : Erdos133.f 10 ≤ 2 := by omega
  have := Nat.mul_le_mul h2 h2
  omega
example : Erdos133.f 10 ≤ 9 := f_le_sub_one (by norm_num)

-- `√n - 1 < f n`: e.g. `9 < f 100`
example : (9 : ℝ) < Erdos133.f 100 := by
  have h := sqrt_sub_one_lt_f (n := 100) (by norm_num)
  have h10 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10] at h
  linarith

-- the eventual bound at `ε = 1/2`
example : ∀ᶠ n : ℕ in atTop, (1 - 1 / 2 : ℝ) * √n ≤ Erdos133.f n :=
  lower_bound (1 / 2) (by norm_num)

/--
info: 'ErdosSwarm.Results.erdos_133_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_133_variants_lower_bound
