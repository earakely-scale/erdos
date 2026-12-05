import ErdosSwarm.Erdos30FactorialPrimeInterval
import ErdosSwarm.Erdos530BonferroniInterval
import ErdosSwarm.Erdos530PoissonOccupancy
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Mean image size in the prime window for Erdős problem 530

For every sufficiently dense sample of the eight-digit box in large dimension,
each prime between `(17/20) √n` and `(15/16) √n` gives mean image size greater
than `(253/400) p √n`. Here `n` is the sample size and the mean is over all
linear maps to the plane. This is the occupancy estimate used in §3 of
`experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
-/

namespace ErdosSwarm.Erdos530PrimeWindowOccupancy

open Filter Finset Erdos530Bonferroni Erdos530DigitMoments Erdos530DigitTuple
  Erdos530PoissonOccupancy

/-- Every sufficiently large cardinality admits a prime in the window above any fixed cutoff. -/
theorem eventually_exists_prime_in_window (cutoff : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ cutoff < p ∧
      (17 / 20 : ℝ) * Real.sqrt n ≤ p ∧ (p : ℝ) ≤ 15 / 16 * Real.sqrt n := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hy := hs.const_mul_atTop (by norm_num : (0 : ℝ) < 15 / 16)
  filter_upwards [hy.eventually Erdos30.eventually_exists_prime_457_div_500,
    hs.eventually_ge_atTop (2 * (cutoff : ℝ) + 1)] with n ⟨p, hp, hlo, hhi⟩ hcut
  change 457 / 500 * (15 / 16 * Real.sqrt n) < (p : ℝ) at hlo
  change 2 * (cutoff : ℝ) + 1 ≤ Real.sqrt n at hcut
  refine ⟨p, hp, ?_, ?_, hhi⟩
  · exact_mod_cast (show (cutoff : ℝ) < p by linarith [Nat.cast_nonneg (α := ℝ) cutoff])
  · linarith [Real.sqrt_nonneg (n : ℝ)]

/-- One dimension threshold gives the strict lower bound on the mean image size
for every dense sample and every prime in the closed window. -/
theorem eventually_lt_meanImageSize :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card →
      (17 / 20 : ℝ) * Real.sqrt X.card ≤ p → (p : ℝ) ≤ 15 / 16 * Real.sqrt X.card →
      (253 / 400 : ℝ) * p * Real.sqrt X.card <
        meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) := by
  filter_upwards [eventually_bonferroniSum_close 6 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 400)] with r herr p hp maps X hX hlo hhi
  let s := Real.sqrt X.card
  let x := (p : ℝ) / s
  let ρ := (X.card : ℝ) / (p : ℝ) ^ 2
  let M := meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hs : 0 < s := by dsimp [s]; linarith only [hp', hhi]
  have hx : 0 < x := div_pos hp' hs
  have hxlo : 17 / 20 ≤ x := (le_div_iff₀ hs).2 hlo
  have hxhi : x ≤ 15 / 16 := (div_le_iff₀ hs).2 hhi
  have hρ : ρ = 1 / x ^ 2 := by
    dsimp [ρ, x, s]
    rw [div_pow, div_div_eq_mul_div, one_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hρle : ρ ≤ 2 := by
    rw [hρ, div_le_iff₀ (sq_pos_of_pos hx)]
    nlinarith only [sq_nonneg (x - 17 / 20), hxlo]
  have hcert := lt_mul_bonferroniSum_six hxlo hxhi
  rw [← hρ] at hcert
  have happrox := (abs_lt.mp (herr p X hX hρle)).1
  have hlower : bonferroniSum 6 (normalizedMoment p X) ≤ M / (p : ℝ) ^ 2 := by
    rw [bonferroniSum_normalizedMoment (maps := maps)]
    exact div_le_div_of_nonneg_right
      (bonferroniSum_even_le_meanImageSize (ZMod p) (ZMod p × ZMod p) _ 3) (sq_nonneg _)
  have hscaled : 253 / 400 < x * (M / (p : ℝ) ^ 2) := calc
    (253 / 400 : ℝ) ≤ 127 / 200 - x * (1 / 400) := by linarith only [hxhi]
    _ < x * bonferroniSum 6 (fun j => ρ ^ j / j.factorial) - x * (1 / 400) :=
      sub_lt_sub_right hcert _
    _ = x * (bonferroniSum 6 (fun j => ρ ^ j / j.factorial) - 1 / 400) := by ring
    _ ≤ x * (M / (p : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      linarith only [happrox, hlower]
  have hid : x * (M / (p : ℝ) ^ 2) = M / ((p : ℝ) * s) := by
    dsimp [x]
    field_simp
  rw [hid] at hscaled
  simpa only [mul_assoc] using (lt_div_iff₀ (mul_pos hp' hs)).mp hscaled

/-- Some plane map has image size strictly above the same threshold as the mean. -/
theorem eventually_exists_large_image :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card →
      (17 / 20 : ℝ) * Real.sqrt X.card ≤ p → (p : ℝ) ≤ 15 / 16 * Real.sqrt X.card →
      ∃ L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
        (253 / 400 : ℝ) * p * Real.sqrt X.card < ((X.image (modRow p)).image L).card := by
  classical
  filter_upwards [eventually_lt_meanImageSize] with r hr p hp X hX hlo hhi
  let := FunLike.fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)
  have hmean := hr p X hX hlo hhi
  rw [meanImageSize, ← Fintype.expect_eq_sum_div_card] at hmean
  obtain ⟨L, _, hL⟩ := Finset.exists_lt_of_lt_expect univ_nonempty hmean
  exact ⟨L, hL⟩

end ErdosSwarm.Erdos530PrimeWindowOccupancy
