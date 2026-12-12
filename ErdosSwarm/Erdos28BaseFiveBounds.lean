import ErdosSwarm.Erdos28BaseFiveCarry
import ErdosSwarm.Erdos28DigitLogExponent

/-!
# Lean-checked bounds for the base-five exponent of the digits `{0, 1, 3}` (Erdős #28)

With `τ = digitLogExponent 5 {0, 1, 3}` this file proves `log 12 / (5 log 5) ≤ τ ≤ log 18 / (5 log 5)`,
that is `0.3087… ≤ τ ≤ 0.3591…`.

* Upper bound: the five carry mixtures have log sum at most `log 18`
  (`sum_log_digitResidueMixture_baseFive`), and `digitBlockLogMean_le_of_mixture` turns this into a
  per-digit bound on the block log mean.
* Lower bound: write `V = A + B` for the total of `baseFivePair k n = (A, B)`. Over the five high
  digits the new totals multiply to `12 V⁵ + 22 A B V³ + 8 A² B² V ≥ 12 V⁵`, so the mean of `log V`
  grows by at least `log 12 / 5` per digit. For `n < 5 ^ k`, `baseFiveRun k n` counts the top run of
  digits below `3` in the `k`-digit block. The digits `3` and `4` clear `B`, and on the digits `0, 1, 2` the count
  `A` never drops while `V` at most triples. So `V ≤ 3 ^ run · A`, and the runs have mean at most
  `3 / 2`. Hence the block log mean of the ordinary count is at least `k log 12 / 5 - (3 / 2) log 3`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset Filter Topology

private theorem baseFive_subset : ({0, 1, 3} : Finset ℕ) ⊆ range 5 := by decide

private theorem baseFive_cover :
    ∀ r < 5, ∃ a ∈ ({0, 1, 3} : Finset ℕ), ∃ b ∈ ({0, 1, 3} : Finset ℕ), a + b = r := by
  decide

/-- The upper bound `τ ≤ log 18 / (5 log 5)` for the base-five digits `{0, 1, 3}`. -/
theorem digitLogExponent_baseFive_le :
    digitLogExponent 5 {0, 1, 3} ≤ Real.log 18 / (5 * Real.log 5) := by
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hmean := digitBlockLogMean_le_of_mixture (q := 5) (D := {0, 1, 3}) (by norm_num)
    baseFive_subset baseFive_cover (H := Real.log 18 / 5) (fun θ hθ => by
      have := (sum_log_digitResidueMixture_baseFive hθ).2
      push_cast
      linarith)
  apply le_of_tendsto (tendsto_digitBlockLogMean_div (by norm_num) baseFive_subset baseFive_cover)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h := hmean k
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 5 * Real.log 5)]

/-- The total `A + B` of the base-five carry pair. -/
noncomputable def baseFiveTotal (k n : ℕ) : ℕ := (baseFivePair k n).1 + (baseFivePair k n).2

/-- For `n < 5 ^ k`, the length of the initial run of digits below `3` in the `k`-digit base-five
expansion of `n`, read from the most significant digit and including leading zeros.
For `n ≥ 5 ^ k` the value is zero, for example `baseFiveRun 1 5 = 0`. -/
def baseFiveRun : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if 3 ≤ n / 5 ^ k then 0 else baseFiveRun k (n % 5 ^ k) + 1

theorem baseFiveRun_succ {k n t : ℕ} (hn : n < 5 ^ k) :
    baseFiveRun (k + 1) (n + 5 ^ k * t) = if 3 ≤ t then 0 else baseFiveRun k n + 1 := by
  have hQ : 0 < 5 ^ k := by positivity
  have hdiv : (n + 5 ^ k * t) / 5 ^ k = t := by
    rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hn, Nat.zero_add]
  have hmod : (n + 5 ^ k * t) % 5 ^ k = n := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  simp only [baseFiveRun, hdiv, hmod]

theorem baseFiveRun_le (k n : ℕ) : baseFiveRun k n ≤ k := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [baseFiveRun]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem one_le_baseFivePair_fst {k n : ℕ} (hn : n < 5 ^ k) : 1 ≤ (baseFivePair k n).1 :=
  one_le_sumRep_digitBlock (by norm_num) baseFive_cover hn

/-- Over the five high digits the new totals multiply to at least `12 V⁵`. -/
theorem twelve_mul_pow_le_prod_baseFiveTotal {k n : ℕ} (hn : n < 5 ^ k) :
    12 * baseFiveTotal k n ^ 5 ≤ ∏ t ∈ range 5, baseFiveTotal (k + 1) (n + 5 ^ k * t) := by
  simp only [prod_range_succ, prod_range_zero, one_mul, baseFiveTotal,
    baseFivePair_succ hn (by norm_num : (0 : ℕ) < 5), baseFivePair_succ hn (by norm_num : 1 < 5),
    baseFivePair_succ hn (by norm_num : 2 < 5), baseFivePair_succ hn (by norm_num : 3 < 5),
    baseFivePair_succ hn (by norm_num : 4 < 5)]
  generalize baseFivePair k n = p
  obtain ⟨A, B⟩ := p
  show 12 * (A + B) ^ 5 ≤ (A + 2 * B) * (2 * A + B + A) * (A + 2 * B + B) * (2 * A + B + 0) *
    (2 * A + 2 * B + 0)
  have hid : (A + 2 * B) * (2 * A + B + A) * (A + 2 * B + B) * (2 * A + B + 0) * (2 * A + 2 * B + 0) =
      12 * (A + B) ^ 5 + 22 * A * B * (A + B) ^ 3 + 8 * A ^ 2 * B ^ 2 * (A + B) := by ring
  rw [hid]
  exact le_add_right (le_add_right le_rfl)

theorem baseFiveTotal_pos {k n : ℕ} (hn : n < 5 ^ k) : 0 < baseFiveTotal k n :=
  lt_of_lt_of_le (one_le_baseFivePair_fst hn) (Nat.le_add_right _ _)

/-- One high digit adds at least `log 12` to the sum of the five logarithms. -/
theorem log_twelve_add_le_sum_log_baseFiveTotal {k n : ℕ} (hn : n < 5 ^ k) :
    Real.log 12 + 5 * Real.log (baseFiveTotal k n) ≤
      ∑ t ∈ range 5, Real.log (baseFiveTotal (k + 1) (n + 5 ^ k * t)) := by
  have hpos : ∀ t ∈ range 5, ((baseFiveTotal (k + 1) (n + 5 ^ k * t) : ℕ) : ℝ) ≠ 0 := by
    intro t ht
    have hlt : n + 5 ^ k * t < 5 ^ (k + 1) := by
      have := mem_range.mp ht
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℕ) < 5) k]
    exact_mod_cast (baseFiveTotal_pos hlt).ne'
  have hV : (0 : ℝ) < baseFiveTotal k n := by exact_mod_cast baseFiveTotal_pos hn
  have hlhs : Real.log 12 + 5 * Real.log (baseFiveTotal k n) =
      Real.log (12 * (baseFiveTotal k n : ℝ) ^ 5) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [← Real.log_prod hpos, ← Nat.cast_prod, hlhs]
  apply Real.log_le_log (by positivity)
  exact_mod_cast twelve_mul_pow_le_prod_baseFiveTotal hn

/-- The block sum of `log V` grows by at least `log 12 / 5` per digit and target. -/
theorem pow_mul_log_twelve_le_sum_log_baseFiveTotal (k : ℕ) :
    (5 : ℝ) ^ k * k * Real.log 12 ≤ 5 * ∑ n ∈ range (5 ^ k), Real.log (baseFiveTotal k n) := by
  induction k with
  | zero => simp [baseFiveTotal, baseFivePair_zero]
  | succ k ih =>
    rw [pow_succ' (5 : ℕ) k, sum_range_mul_radix, sum_comm]
    have hstep := sum_le_sum fun n (hn : n ∈ range (5 ^ k)) =>
      log_twelve_add_le_sum_log_baseFiveTotal (mem_range.mp hn)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hstep
    push_cast at hstep ⊢
    rw [pow_succ]
    linarith

/-- The total is at most `3 ^ run` times the ordinary count. -/
theorem baseFiveTotal_le_pow_mul {k n : ℕ} (hn : n < 5 ^ k) :
    baseFiveTotal k n ≤ 3 ^ baseFiveRun k n * (baseFivePair k n).1 := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    simp [baseFiveTotal, baseFivePair_zero, baseFiveRun]
  | succ k ih =>
    have hQ : 0 < 5 ^ k := by positivity
    obtain ⟨m, t, hm, ht, rfl⟩ : ∃ m t, m < 5 ^ k ∧ t < 5 ∧ n = m + 5 ^ k * t :=
      ⟨n % 5 ^ k, n / 5 ^ k, Nat.mod_lt _ hQ,
        (Nat.div_lt_iff_lt_mul hQ).mpr (by rw [Nat.mul_comm, ← pow_succ]; exact hn), (Nat.mod_add_div n _).symm⟩
    have h := ih hm
    rw [baseFiveTotal, baseFiveRun_succ hm, baseFivePair_succ hm ht]
    rw [baseFiveTotal] at h
    generalize baseFivePair k m = p at h ⊢
    obtain ⟨A, B⟩ := p
    generalize baseFiveRun k m = L at h ⊢
    simp only at h
    interval_cases t <;> simp [baseFiveStep, pow_succ] <;>
      nlinarith [Nat.zero_le (3 ^ L * A), Nat.zero_le (3 ^ L * B)]

/-- The top runs of digits below `3` have mean at most `3 / 2`. -/
theorem two_mul_sum_baseFiveRun_le (k : ℕ) :
    2 * ∑ n ∈ range (5 ^ k), baseFiveRun k n ≤ 3 * 5 ^ k := by
  induction k with
  | zero => simp [baseFiveRun]
  | succ k ih =>
    have h : ∀ t ∈ range 5, ∑ n ∈ range (5 ^ k), baseFiveRun (k + 1) (n + 5 ^ k * t) =
        if 3 ≤ t then 0 else ∑ n ∈ range (5 ^ k), baseFiveRun k n + 5 ^ k := by
      intro t _
      rw [sum_congr rfl fun n hn => baseFiveRun_succ (t := t) (mem_range.mp hn)]
      split_ifs <;> simp [sum_add_distrib]
    rw [pow_succ' (5 : ℕ) k, sum_range_mul_radix, sum_congr rfl h]
    simp only [sum_range_succ, sum_range_zero]
    norm_num
    omega

/-- The block log mean of the ordinary count is at least `k log 12 / 5 - (3 / 2) log 3`. -/
theorem digitBlockLogMean_baseFive_ge (k : ℕ) :
    (k : ℝ) * Real.log 12 / 5 - 3 / 2 * Real.log 3 ≤ digitBlockLogMean 5 {0, 1, 3} k := by
  have h5 : (0 : ℝ) < 5 ^ k := by positivity
  have hterm : ∀ n ∈ range (5 ^ k),
      Real.log (baseFiveTotal k n) - baseFiveRun k n * Real.log 3 ≤
        Real.log (sumRep (digitFamily 5 {0, 1, 3}) n) := by
    intro n hn
    have hn := mem_range.mp hn
    rw [sumRep_digitFamily_eq_block_of_lt (q := 5) (D := {0, 1, 3}) (by norm_num) (by decide) hn]
    have hA : (0 : ℝ) < (baseFivePair k n).1 := by exact_mod_cast one_le_baseFivePair_fst hn
    have hle : (baseFiveTotal k n : ℝ) ≤ (3 : ℝ) ^ baseFiveRun k n * (baseFivePair k n).1 := by
      exact_mod_cast baseFiveTotal_le_pow_mul hn
    have hV : (0 : ℝ) < baseFiveTotal k n := by exact_mod_cast baseFiveTotal_pos hn
    have := Real.log_le_log hV hle
    rw [Real.log_mul (by positivity) hA.ne', Real.log_pow] at this
    change _ ≤ Real.log ((baseFivePair k n).1 : ℝ)
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul] at hsum
  have hrun : (2 : ℝ) * ∑ n ∈ range (5 ^ k), (baseFiveRun k n : ℝ) ≤ 3 * 5 ^ k := by
    exact_mod_cast two_mul_sum_baseFiveRun_le k
  have htot := pow_mul_log_twelve_le_sum_log_baseFiveTotal k
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [digitBlockLogMean, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hrun hlog3]

/-- The lower bound `log 12 / (5 log 5) ≤ τ` for the base-five digits `{0, 1, 3}`. -/
theorem le_digitLogExponent_baseFive :
    Real.log 12 / (5 * Real.log 5) ≤ digitLogExponent 5 {0, 1, 3} := by
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hf : Tendsto (fun k : ℕ => Real.log 12 / (5 * Real.log 5) -
      (3 / 2 * Real.log 3 / Real.log 5) / k) atTop (𝓝 (Real.log 12 / (5 * Real.log 5))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat
      (3 / 2 * Real.log 3 / Real.log 5))
  refine le_of_tendsto_of_tendsto hf
    (tendsto_digitBlockLogMean_div (by norm_num) baseFive_subset baseFive_cover) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h := digitBlockLogMean_baseFive_ge k
  have key : (Real.log 12 / (5 * Real.log 5) - (3 / 2 * Real.log 3 / Real.log 5) / k) *
      ((k : ℝ) * Real.log 5) = k * Real.log 12 / 5 - 3 / 2 * Real.log 3 := by
    field_simp
  push_cast
  rw [le_div_iff₀ (by positivity), key]
  exact h

end ErdosSwarm.Erdos28Windows
