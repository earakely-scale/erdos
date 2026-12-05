import ErdosSwarm.Erdos530Bonferroni
import ErdosSwarm.Erdos530DigitMoments
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Poisson mean occupancy of dense digit samples

Theorem 1 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
For a sample of size `n` in the eight-digit box, average its image size over
all linear maps to the plane of size `q = p²`. The occupied fraction approaches
`1 - exp (-n/q)` uniformly when `8^r ≤ C(49r+1)n` for a fixed positive
integer `C` and `n/q` stays bounded.
-/

namespace ErdosSwarm.Erdos530PoissonOccupancy

open Finset Filter Erdos530Bonferroni Erdos530DigitTuple Erdos530DigitMoments
  Erdos530ProjectionMoments
open scoped Topology

private theorem bonferroniSum_pow_div_factorial (h : ℕ) (x : ℝ) :
    bonferroniSum h (fun j => x ^ j / j.factorial) =
      1 - ∑ j ∈ range (h + 1), (-x) ^ j / j.factorial := by
  have hterm (k : ℕ) : (-1 : ℝ) ^ k * (x ^ (k + 1) / (k + 1).factorial) =
      -((-x) ^ (k + 1) / (k + 1).factorial) := by
    rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ (-1 : ℝ)]
    ring
  simp only [bonferroniSum, hterm, sum_neg_distrib, sum_range_succ', pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  ring

/-- One truncation order works on the whole interval, by the summable
majorant `b^j / j!` for the exponential series. -/
private theorem exists_uniform_exp_truncation (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ x ∈ Set.Icc 0 b,
      |bonferroniSum h (fun j => x ^ j / j.factorial) - (1 - Real.exp (-x))| < δ := by
  have hu := tendstoUniformlyOn_tsum_nat (NormedSpace.expSeries_div_summable b)
    (s := Set.Icc 0 b) (f := fun (j : ℕ) (x : ℝ) => (-x) ^ j / j.factorial)
    (by
      intro j x hx
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx.1,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (Nat.cast_nonneg _))
  obtain ⟨H, hH⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu δ hδ)
  refine ⟨H, fun h hh x hx => ?_⟩
  have htail := hH (h + 1) (by omega) x hx
  simp only [Real.dist_eq, (NormedSpace.expSeries_div_hasSum_exp (-x)).tsum_eq,
    ← Real.exp_eq_exp_ℝ] at htail
  rwa [bonferroniSum_pow_div_factorial, sub_sub_sub_cancel_left]

/-- At any fixed order, the alternating sum of the normalized collision means
approaches the corresponding exponential polynomial uniformly in the sample and prime. -/
theorem eventually_bonferroniSum_close_of_density_mul {C : ℕ} (hC : 0 < C) (h : ℕ)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ C * (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |bonferroniSum h (normalizedMoment p X) -
          bonferroniSum h (fun j => ((X.card : ℝ) / (p : ℝ) ^ 2) ^ j / j.factorial)| < ε := by
  let δ := ε / ((h : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hm := (eventually_all_finset (range h)).2 fun k _ =>
    eventually_normalizedMoment_close_of_density_mul hC (Nat.succ_pos k) hb hδ
  filter_upwards [hm] with r hr p hp X hX hρ
  simp only [bonferroniSum, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans_lt ?_
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc
    _ ≤ ∑ _k ∈ range h, δ := sum_le_sum fun k hk => (hr k hk p X hX hρ).le
    _ = (h : ℝ) * δ := by simp
    _ < ((h : ℝ) + 1) * δ := by linarith
    _ = ε := by dsimp [δ]; field_simp

/-- Uniform Bonferroni approximation under the density of a largest digit level. -/
theorem eventually_bonferroniSum_close (h : ℕ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |bonferroniSum h (normalizedMoment p X) -
          bonferroniSum h (fun j => ((X.card : ℝ) / (p : ℝ) ^ 2) ^ j / j.factorial)| < ε := by
  simpa only [one_mul] using eventually_bonferroniSum_close_of_density_mul Nat.zero_lt_one h hb hε

/-- Normalizing each collision moment divides the whole alternating sum by the plane size. -/
theorem bonferroniSum_normalizedMoment {r p : ℕ} [Fact p.Prime]
    [maps : Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]
    (X : Finset (Fin r → Fin 8)) (h : ℕ) :
    bonferroniSum h (normalizedMoment p X) =
      bonferroniSum h (meanCollisions (ZMod p) (ZMod p × ZMod p) (X.image (modRow p))) /
        (p : ℝ) ^ 2 := by
  simp only [bonferroniSum, normalizedMoment_eq_meanCollisions (maps := maps),
    ← mul_div_assoc, sum_div]

/-- Uniform Poisson mean occupancy with any fixed positive density multiplier.
The dimension threshold depends only on `C`, `b` and `ε`. -/
theorem eventually_meanImageSize_div_close_of_density_mul {C : ℕ} (hC : 0 < C)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ C * (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) / (p : ℝ) ^ 2 -
          (1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2)))| < ε := by
  obtain ⟨m, hm⟩ := exists_uniform_exp_truncation b (half_pos hε)
  filter_upwards [eventually_bonferroniSum_close_of_density_mul hC (2 * m) hb (half_pos hε),
    eventually_bonferroniSum_close_of_density_mul hC (2 * m + 1) hb (half_pos hε)] with
    r he ho p hp maps X hX hρ
  let ρ := (X.card : ℝ) / (p : ℝ) ^ 2
  have hx : ρ ∈ Set.Icc 0 b := ⟨by dsimp [ρ]; positivity, hρ⟩
  have heven := (abs_lt.mp (he p X hX hρ)).1
  have hodd := (abs_lt.mp (ho p X hX hρ)).2
  have hpolyEven := (abs_lt.mp (hm (2 * m) (by omega) ρ hx)).1
  have hpolyOdd := (abs_lt.mp (hm (2 * m + 1) (by omega) ρ hx)).2
  let A := X.image (modRow p)
  have hlower := div_le_div_of_nonneg_right
    (bonferroniSum_even_le_meanImageSize (ZMod p) (ZMod p × ZMod p) A m) (sq_nonneg (p : ℝ))
  have hupper := div_le_div_of_nonneg_right
    (meanImageSize_le_bonferroniSum_odd (ZMod p) (ZMod p × ZMod p) A m) (sq_nonneg (p : ℝ))
  rw [← bonferroniSum_normalizedMoment X] at hlower hupper
  apply abs_lt.mpr
  exact ⟨by linarith only [hlower, heven, hpolyEven], by linarith only [hupper, hodd, hpolyOdd]⟩

/-- Uniform Poisson mean occupancy (Theorem 1). A single dimension threshold
works for every prime and every dense sample with ratio at most `b`. The mean
uses all plane linear maps, including the zero map. -/
theorem eventually_meanImageSize_div_close {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) / (p : ℝ) ^ 2 -
          (1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2)))| < ε := by
  simpa only [one_mul] using eventually_meanImageSize_div_close_of_density_mul Nat.zero_lt_one hb hε

/-- Sequence form of Theorem 1, with dimensions tending to infinity.
Both the prime and the sample can vary along the sequence. -/
theorem tendsto_meanImageSize_div {r p : ℕ → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Fintype ((Fin (r i) → ZMod (p i)) →ₗ[ZMod (p i)] ZMod (p i) × ZMod (p i))]
    (X : (i : ℕ) → Finset (Fin (r i) → Fin 8)) {z : ℝ} (hr : Tendsto r atTop atTop)
    (hX : ∀ᶠ i in atTop, 8 ^ r i ≤ (49 * r i + 1) * (X i).card)
    (hρ : Tendsto (fun i => ((X i).card : ℝ) / (p i : ℝ) ^ 2) atTop (𝓝 z)) :
    Tendsto (fun i => meanImageSize (ZMod (p i)) (ZMod (p i) × ZMod (p i))
      ((X i).image (modRow (p i))) / (p i : ℝ) ^ 2) atTop (𝓝 (1 - Real.exp (-z))) := by
  let ρ (i : ℕ) := ((X i).card : ℝ) / (p i : ℝ) ^ 2
  let b := |z| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound := hρ.eventually_lt_const (show z < b by dsimp [b]; linarith [le_abs_self z])
  have herr : Tendsto (fun i => meanImageSize (ZMod (p i)) (ZMod (p i) × ZMod (p i))
      ((X i).image (modRow (p i))) / (p i : ℝ) ^ 2 - (1 - Real.exp (-ρ i))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr.eventually (eventually_meanImageSize_div_close hb hε), hX, hbound]
      with i hi hd hρi
    simpa only [Real.dist_eq, sub_zero] using hi (p i) (X i) hd hρi.le
  simpa [ρ] using herr.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ.neg.rexp)

end ErdosSwarm.Erdos530PoissonOccupancy
