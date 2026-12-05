import ErdosSwarm.Erdos530PoissonOccupancy
import ErdosSwarm.Erdos530TaggedProjection
import Mathlib.Data.FunLike.Fintype

/-!
# Concentration of the empty fraction of a projected digit sample

For a sample of size `n` and a plane of size `q = p²`, the fraction of empty
cells approaches `exp (-n/q)` in mean square and in probability. A single
dimension threshold works for all dense samples and primes with bounded `n/q`.
The two moments come from the Poisson mean for the original sample and for two
copies distinguished by an extra binary digit.
-/

namespace ErdosSwarm.Erdos530ProjectionConcentration

open Filter Finset Erdos530Bonferroni Erdos530DigitTuple Erdos530PoissonOccupancy
  Erdos530TaggedProjection
open scoped BigOperators

/-- Fraction of the prime-field plane missed by one linear map on the reduced sample. -/
noncomputable def emptyFraction {r : ℕ} (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) : ℝ :=
  1 - (((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2

private theorem expect_emptyFraction {r p : ℕ} [Fact p.Prime]
    [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)) :
    (𝔼 L, emptyFraction p X L) =
      1 - meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) / (p : ℝ) ^ 2 := by
  unfold emptyFraction meanImageSize
  rw [expect_sub_distrib, Fintype.expect_const, ← expect_div, Fintype.expect_eq_sum_div_card]

private theorem expect_sq_sub_lt {ι : Type*} [Fintype ι] [Nonempty ι] (U : ι → ℝ)
    {a η : ℝ} (ha : a ∈ Set.Icc 0 1) (hη : 0 < η)
    (h₁ : a - η ≤ 𝔼 i, U i) (h₂ : (𝔼 i, U i ^ 2) < a ^ 2 + η) :
    (𝔼 i, (U i - a) ^ 2) < 3 * η := by
  have hpoly (x : ℝ) : (x - a) ^ 2 = x ^ 2 - (2 * a) * x + a ^ 2 := by ring
  simp_rw [hpoly]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ ha.1, mul_le_mul_of_nonneg_right ha.2 hη.le]

/-- The squared deviation from the Poisson empty fraction has uniformly vanishing mean. -/
theorem eventually_mean_sq_emptyFraction_sub_exp_lt {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        (𝔼 L, (emptyFraction p X L - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))) ^ 2) < ε := by
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_meanImageSize_div_close_of_density_mul
    (by decide : 0 < 4) (show 0 < 2 * b by positivity) hη)
  filter_upwards [eventually_meanImageSize_div_close hb hη, eventually_ge_atTop R] with
    r hfirst hr p hp maps X hX hρ
  let : Fintype ((Fin (r + 1) → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := FunLike.fintype _
  let ρ := (X.card : ℝ) / (p : ℝ) ^ 2
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hdensity : 8 ^ (r + 1) ≤ 4 * (49 * (r + 1) + 1) * (taggedRows X X).card := by
    rw [pow_succ, card_taggedRows]
    calc
      _ ≤ ((49 * r + 1) * X.card) * 8 := Nat.mul_le_mul_right 8 hX
      _ ≤ _ := by nlinarith
  have hratio : ((taggedRows X X).card : ℝ) / (p : ℝ) ^ 2 = ρ + ρ := by
    rw [card_taggedRows, Nat.cast_add, add_div]
  have hsecond := hR (r + 1) (by omega) p (taggedRows X X) hdensity
    (by rw [hratio]; linarith only [show ρ ≤ b from hρ])
  rw [hratio, neg_add, Real.exp_add, ← sq] at hsecond
  have h₁ := (abs_lt.mp (hfirst p X hX hρ)).2
  have h₂ := (abs_lt.mp hsecond).1
  have ha : Real.exp (-ρ) ∈ Set.Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ₀)⟩
  calc
    _ < 3 * η := by
      apply expect_sq_sub_lt (emptyFraction p X) ha hη
      · rw [expect_emptyFraction]
        dsimp only [ρ]
        linarith only [h₁]
      · unfold emptyFraction
        rw [expect_sq_emptyFraction (p := p) X]
        linarith only [h₂]
    _ = ε := by dsimp [η]; ring

/-- Counting Markov bound for a squared deviation on a uniformly sampled finite type. -/
theorem sq_mul_fraction_abs_ge_le_expect_sq {ι : Type*} [Fintype ι] (f : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 * (((univ.filter fun i => δ ≤ |f i|).card : ℝ) / Fintype.card ι) ≤ 𝔼 i, f i ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let bad := univ.filter fun i => δ ≤ |f i|
  calc
    δ ^ 2 * (bad.card : ℝ) = ∑ _i ∈ bad, δ ^ 2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ bad, f i ^ 2 := by
      apply sum_le_sum
      intro i hi
      simpa only [sq_abs] using pow_le_pow_left₀ hδ (mem_filter.mp hi).2 2
    _ ≤ ∑ i, f i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg (f i)

/-- One dimension threshold bounds both the mean-square error and the fraction of all
linear maps whose absolute deviation reaches or exceeds the given positive threshold. -/
theorem eventually_emptyFraction_concentration {b ε δ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        let f := fun L => emptyFraction p X L - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
        (𝔼 L, f L ^ 2) < ε ∧ ((univ.filter fun L => δ ≤ |f L|).card : ℝ) /
          Fintype.card ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) < ε := by
  have hδ₂ := sq_pos_of_pos hδ
  filter_upwards [eventually_mean_sq_emptyFraction_sub_exp_lt hb (lt_min hε (mul_pos hδ₂ hε))] with
    r hr p hp maps X hX hρ
  have h := hr p X hX hρ
  refine ⟨h.trans_le (min_le_left ..), ?_⟩
  apply (mul_lt_mul_iff_right₀ hδ₂).mp
  exact (sq_mul_fraction_abs_ge_le_expect_sq _ hδ.le).trans_lt (h.trans_le (min_le_right ..))

end ErdosSwarm.Erdos530ProjectionConcentration
