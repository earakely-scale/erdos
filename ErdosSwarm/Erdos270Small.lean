import FormalConjectures.ErdosProblems.«270»

/-!
# Two constant inputs for the Erdős #270 series

For the constant zero function, each empty product contributes one, so the divergent
series has Lean's default total sum of zero. For the constant two function, each
term is the difference of two consecutive reciprocals, and the sum telescopes to one half.
-/

open Filter Finset
open scoped Topology

namespace ErdosSwarm.Erdos270Small

/-- The series is nonnegative for every input function. -/
theorem series_nonneg (f : ℕ → ℕ) : 0 ≤ Erdos270.series f :=
  tsum_nonneg fun _ => by positivity

/-- At the constant zero function, the divergent sum of ones has total sum zero. -/
theorem series_zero : Erdos270.series (fun _ => 0) = 0 := by
  simp [Erdos270.series]

/-- At the constant one function, the harmonic tail diverges, so its total sum is zero. -/
theorem series_one : Erdos270.series (fun _ => 1) = 0 := by
  simp only [Erdos270.series, Icc_self, prod_singleton]
  apply tsum_eq_zero_of_not_summable
  exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹) 2).not.2
    Real.not_summable_natCast_inv

/-- At the constant two function, the series sums to one half. -/
theorem series_two : Erdos270.series (fun _ => 2) = 1 / 2 := by
  let a (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
  have hterm (n : ℕ) :
      (∏ i ∈ Icc (n + 2) (n + 1 + 2), (i : ℝ))⁻¹ = a n - a (n + 1) := by
    rw [prod_Icc_succ_top (a := n + 2) (b := n + 2) (Nat.le_succ _), Icc_self, prod_singleton]
    simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  have ha : Tendsto a atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  unfold Erdos270.series
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2
  simp_rw [hterm, sum_range_sub']
  simpa [a, one_div] using (tendsto_const_nhds (x := a 0)).sub ha

/-- At the constant three function, the series telescopes to one twelfth. -/
theorem series_three : Erdos270.series (fun _ => 3) = 1 / 12 := by
  let a (n : ℕ) : ℝ := (2 : ℝ)⁻¹ * ((n + 2 : ℕ) : ℝ)⁻¹ * ((n + 3 : ℕ) : ℝ)⁻¹
  have hterm (n : ℕ) :
      (∏ i ∈ Icc (n + 2) (n + 1 + 3), (i : ℝ))⁻¹ = a n - a (n + 1) := by
    rw [prod_Icc_succ_top (a := n + 2) (b := n + 3) (by omega),
      prod_Icc_succ_top (a := n + 2) (b := n + 2) (Nat.le_succ _), Icc_self, prod_singleton]
    simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  have hlim (k : ℕ) : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using ((hlim 2).const_mul (2 : ℝ)⁻¹).mul (hlim 3)
  unfold Erdos270.series
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2
  simp_rw [hterm, sum_range_sub']
  have hzero : a 0 = 1 / 12 := by norm_num [a]
  simpa [sub_zero, hzero] using (tendsto_const_nhds (x := a 0)).sub ha

end ErdosSwarm.Erdos270Small
