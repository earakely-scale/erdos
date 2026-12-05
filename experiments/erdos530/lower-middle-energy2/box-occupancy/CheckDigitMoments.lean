import ErdosSwarm

/-!
# Fixed-order collision moment checks from the root import

The singleton moment is exact. At order two the finite-sample deficit is
exactly `n / (2 q²)`. The uniform theorem also applies when both the sample
and the prime vary with dimension, including sequences of density ratios
converging to zero.
-/

namespace CheckDigitMoments

open Finset Filter ErdosSwarm.Erdos530DigitTuple ErdosSwarm.Erdos530DigitMoments
  ErdosSwarm.Erdos530RankMoments ErdosSwarm.Erdos530ProjectionMoments
open scoped Topology

section Finite

variable {r p : ℕ} [Fact p.Prime] (hp : 7 < p) (X : Finset (Fin r → Fin 8))

private noncomputable local instance :
    Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := by
  have : Finite ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := Module.finite_of_finite (ZMod p)
  exact Fintype.ofFinite _

example : normalizedMoment p X 1 = (X.card : ℝ) / (p : ℝ) ^ 2 := by
  rw [normalizedMoment_eq_meanCollisions]
  have h := meanCollisions_div_card_eq_correction (ZMod p) (ZMod p × ZMod p) (X.image (modRow p))
    (by decide : 0 < 1)
  simpa [Fintype.card_prod, ZMod.card, sq, card_image_of_injective _ (modRow_injective hp)] using h

include hp in
private theorem pair_moment : normalizedMoment p X 2 = (X.card.choose 2 : ℝ) / ((p : ℝ) ^ 2) ^ 2 := by
  rw [normalizedMoment_eq_meanCollisions, meanCollisions_two, Fintype.card_prod, ZMod.card,
    card_image_of_injective _ (modRow_injective hp), Nat.cast_mul]
  ring

example : ((X.card : ℝ) / (p : ℝ) ^ 2) ^ 2 / 2 - normalizedMoment p X 2 =
    X.card / (2 * ((p : ℝ) ^ 2) ^ 2) := by
  rw [pair_moment hp X, Nat.cast_choose_two]
  ring

private instance : Fact (Nat.Prime 53) := ⟨by decide⟩

private def fourDigits : Finset (Fin 2 → Fin 8) := {fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3}

-- The points (0,0), (1,1), (2,2) and (3,3) give four triples on the same diagonal.
example : normalizedMoment 53 fourDigits 3 = (4 : ℝ) / 2809 ^ 2 := by
  let A := fourDigits.image (modRow 53)
  have hdiag : Collinear (ZMod 53) (A : Set (Fin 2 → ZMod 53)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, fun _ => 1, ?_⟩
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine ⟨(u 0).val, ?_⟩
    have hc : ∀ v ∈ fourDigits, ∀ i, v i = v 0 := by decide
    funext i
    simp [modRow, hc u hu i]
  have hweight (T : Finset (Fin 2 → ZMod 53)) (hT : T ∈ A.powersetCard 3) :
      collisionWeight (ZMod 53) (ZMod 53 × ZMod 53) T = 1 / 2809 := by
    have hcol := hdiag.subset (coe_subset.mpr (mem_powersetCard.mp hT).1)
    rw [collisionWeight_three _ _ (mem_powersetCard.mp hT).2, if_pos hcol]
    norm_num [Fintype.card_prod, ZMod.card]
  rw [normalizedMoment_eq_meanCollisions, meanCollisions_eq_sum,
    sum_congr rfl hweight, sum_const, card_powersetCard, show A.card = 4 by decide]
  norm_num [Nat.choose]

end Finite

-- An order beyond the sample size, so the binomial term is zero.
example : |(Nat.choose 4 5 : ℝ) / (2809 : ℝ) ^ 5 - (4 / 2809 : ℝ) ^ 5 / 120| ≤
    (10 / 120 : ℝ) * (4 / 2809 : ℝ) ^ 4 / 2809 := by
  simpa [show Nat.factorial 5 = 120 by decide, show Nat.choose 5 2 = 10 by decide] using
    choose_div_pow_error 4 5 (by decide) (show (0 : ℝ) < 2809 by norm_num)

example {j : ℕ} (hj : 0 < j) (p : ℕ → ℕ) [∀ r, Fact (p r).Prime]
    (X : (r : ℕ) → Finset (Fin r → Fin 8)) {z : ℝ}
    (hX : ∀ᶠ r : ℕ in atTop, 8 ^ r ≤ (49 * r + 1) * (X r).card)
    (hρ : Tendsto (fun r => ((X r).card : ℝ) / (p r : ℝ) ^ 2) atTop (𝓝 z)) :
    Tendsto (fun r => normalizedMoment (p r) (X r) j) atTop (𝓝 (z ^ j / j.factorial)) := by
  let b := |z| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound := hρ.eventually_lt_const (show z < b by dsimp [b]; linarith [le_abs_self z])
  have herror : Tendsto (fun r => normalizedMoment (p r) (X r) j -
      (((X r).card : ℝ) / (p r : ℝ) ^ 2) ^ j / j.factorial) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_normalizedMoment_close hj hb hε, hX, hbound] with r hr hd hρr
    simpa only [Real.dist_eq, sub_zero] using hr (p r) (X r) hd hρr.le
  simpa using herror.add ((hρ.pow j).div_const (j.factorial : ℝ))

end CheckDigitMoments
