import ErdosSwarm

/-! # Uniform dimension thresholds and the exact ternary second moment -/

namespace CheckProjectionConcentration

open Filter Finset ErdosSwarm.Erdos530Bonferroni ErdosSwarm.Erdos530DigitTuple
  ErdosSwarm.Erdos530PoissonOccupancy ErdosSwarm.Erdos530ProjectionConcentration
  ErdosSwarm.Erdos530TaggedProjection
open scoped BigOperators

private noncomputable local instance (r p : ℕ) [Fact p.Prime] :
    Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := FunLike.fintype _

example (C : ℕ) (hC : 0 < C) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ C * (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) / (p : ℝ) ^ 2 -
          (1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2)))| < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_meanImageSize_div_close_of_density_mul hC hb hε)
  exact ⟨R, fun r hr p _ X => hR r hr p X⟩

-- The same R works for both bounds, including ratios arbitrarily close to zero.
example {b ε δ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        let a := Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
        let U := fun L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p =>
          1 - (((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2
        let maps := Fintype.card ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)
        (∑ L, (U L - a) ^ 2) / maps < ε ∧
          ((univ.filter fun L => δ ≤ |U L - a|).card : ℝ) / maps < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_emptyFraction_concentration hb hε hδ)
  refine ⟨R, fun r hr p _ X hX hρ => ?_⟩
  have h := hR r hr p X hX hρ
  constructor
  · rw [← Fintype.expect_eq_sum_div_card]
    exact h.1
  · exact h.2

private abbrev K := ZMod 3
private abbrev Plane := K × K

private def sample : Finset (Fin 2 → Fin 8) :=
  {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 0]}

private noncomputable def columns : (Fin 2 → Plane) ≃ ((Fin 2 → K) →ₗ[K] Plane) :=
  ((Pi.basisFun K (Fin 2)).constr K).toEquiv

private def occupied (c : Fin 2 → Plane) : ℕ :=
  (sample.image fun x => ((x 0).val : K) • c 0 + ((x 1).val : K) • c 1).card

private theorem card_image_columns (c : Fin 2 → Plane) :
    ((sample.image (modRow 3)).image (columns c)).card = occupied c := by
  rw [occupied, image_image]
  apply congrArg card
  apply image_congr
  intro x _
  change (Pi.basisFun K (Fin 2)).constr K c (modRow 3 x) = _
  simp only [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    Fin.sum_univ_two, modRow]

-- Enumerate the 81 maps via their two columns and count the squared number of missed cells.
private theorem ternary_mean_sq :
    (𝔼 L, emptyFraction 3 sample L ^ 2) = 1648 / 6561 := by
  have hcount : ∑ c : Fin 2 → Plane, (9 - (occupied c : ℤ)) ^ 2 = 1648 := by decide +kernel
  have hterm (c : Fin 2 → Plane) : (1 - (occupied c : ℝ) / (3 : ℝ) ^ 2) ^ 2 =
      (((9 - (occupied c : ℤ)) ^ 2 : ℤ) : ℝ) / 81 := by push_cast; ring
  rw [Fintype.expect_eq_sum_div_card, ← columns.sum_comp, ← Fintype.card_congr columns]
  simp only [emptyFraction, Nat.cast_ofNat, card_image_columns, hterm, ← sum_div, ← Int.cast_sum, hcount]
  norm_num [Fintype.card_fun, Fintype.card_prod, ZMod.card, Plane, K]

-- The same rational number follows from the mean on the twelve prefixed rows.
example : 1 - meanImageSize K Plane ((taggedRows sample sample).image (modRow 3)) / (3 : ℝ) ^ 2 =
    1648 / 6561 :=
  (expect_sq_emptyFraction (p := 3) sample).symm.trans ternary_mean_sq

#print axioms ErdosSwarm.Erdos530PoissonOccupancy.eventually_meanImageSize_div_close_of_density_mul
#print axioms ErdosSwarm.Erdos530ProjectionConcentration.eventually_mean_sq_emptyFraction_sub_exp_lt
#print axioms ErdosSwarm.Erdos530ProjectionConcentration.sq_mul_fraction_abs_ge_le_expect_sq
#print axioms ErdosSwarm.Erdos530ProjectionConcentration.eventually_emptyFraction_concentration

end CheckProjectionConcentration
