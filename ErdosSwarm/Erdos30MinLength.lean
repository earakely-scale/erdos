import ErdosSwarm.Erdos30Equivalent
import ErdosSwarm.Erdos30Plateaus

/-!
# Erdős Problem 30 in terms of shortest Golomb rulers

`minLength k` is the least `N` such that `[1, N]` contains a Sidon set with `k` elements; for
`k ≥ 1` it is one more than the length of a shortest Golomb ruler with `k` marks. As a function
of `k` it is the lower inverse of the monotone function `h`, so an error term `O(N ^ ε)` in
`h N = √N + O(N ^ ε)` is the same as an error term `O(k ^ (1 + 2 * ε))` in
`minLength k = k ^ 2 + O(k ^ (1 + 2 * ε))`.

This is only a reformulation: it gives no new bound for `h`, and both sides of the last
equivalence remain open.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter

local notation "h" => _root_.Erdos30.h

/-- The least `N` such that `[1, N]` contains a Sidon set with `k` elements. -/
noncomputable def minLength (k : ℕ) : ℕ := sInf {N | k ≤ h N}

private theorem le_h_minLength (k : ℕ) : k ≤ h (minLength k) := by
  obtain ⟨N, hN⟩ := exists_h_eq k
  exact Nat.sInf_mem (s := {N | k ≤ h N}) ⟨N, hN.ge⟩

/-- `minLength` is the lower inverse of `h`. -/
theorem minLength_le_iff {k N : ℕ} : minLength k ≤ N ↔ k ≤ h N :=
  ⟨fun hN => (le_h_minLength k).trans (h_mono hN), fun hk => Nat.sInf_le hk⟩

/-- The value of `h` at `minLength k` is exactly `k`. -/
theorem h_minLength (k : ℕ) : h (minLength k) = k := by
  obtain ⟨N, hN⟩ := exists_h_eq k
  exact le_antisymm ((h_mono (minLength_le_iff.mpr hN.ge)).trans hN.le) (le_h_minLength k)

private theorem tendsto_minLength_atTop : Tendsto minLength atTop atTop :=
  tendsto_atTop_mono (fun k => (le_h_minLength k).trans (h_le_self _)) tendsto_id

private theorem sq_rpow {x : ℝ} (hx : 0 ≤ x) (ε : ℝ) : (x ^ 2) ^ ε = x ^ (2 * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat]

/-- For each `ε ≥ 0`, the error term `O(N ^ ε)` for `h N` is equivalent to the error term
`O(k ^ (1 + 2 * ε))` for `minLength k`. -/
theorem isBigO_h_sub_sqrt_iff_minLength {ε : ℝ} (hε : 0 ≤ ε) :
    ((fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      (fun k : ℕ => (minLength k : ℝ) - (k : ℝ) ^ 2) =O[atTop] fun k : ℕ => (k : ℝ) ^ (1 + 2 * ε) := by
  constructor
  · intro H
    obtain ⟨C, hC, hH⟩ := H.exists_nonneg
    obtain ⟨c, hc, hs⟩ := isTheta_h_sqrt.2.exists_nonneg
    refine isBigO_iff.mpr ⟨C * (c ^ 2) ^ ε * (1 + c), ?_⟩
    filter_upwards [tendsto_minLength_atTop.eventually hH.bound,
      tendsto_minLength_atTop.eventually hs.bound, eventually_gt_atTop 0] with k h1 h2 hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hm : (0 : ℝ) ≤ minLength k := Nat.cast_nonneg _
    rw [h_minLength, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hm _)] at h1
    rw [h_minLength, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_natCast] at h2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hk'.le _)]
    have hsq := Real.sq_sqrt hm
    have h0 := Real.sqrt_nonneg (minLength k : ℝ)
    have hle : (minLength k : ℝ) ≤ c ^ 2 * (k : ℝ) ^ 2 := by
      rw [← hsq, ← mul_pow]
      exact pow_le_pow_left₀ h0 h2 2
    have hpow : (minLength k : ℝ) ^ ε ≤ (c ^ 2) ^ ε * (k : ℝ) ^ (2 * ε) := by
      rw [← sq_rpow hk'.le, ← Real.mul_rpow (sq_nonneg c) (sq_nonneg _)]
      exact Real.rpow_le_rpow hm hle hε
    have hfac : (minLength k : ℝ) - (k : ℝ) ^ 2 =
        -(((k : ℝ) - Real.sqrt (minLength k)) * (k + Real.sqrt (minLength k))) := by
      linear_combination -hsq
    rw [hfac, abs_neg, abs_mul, abs_of_nonneg (add_nonneg hk'.le h0), Real.rpow_add hk',
      Real.rpow_one]
    calc _ ≤ C * ((c ^ 2) ^ ε * (k : ℝ) ^ (2 * ε)) * ((1 + c) * k) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hpow hC)) (by linarith)
            (add_nonneg hk'.le h0) (by positivity)
      _ = _ := by ring
  · intro H
    obtain ⟨C, hC, hH⟩ := H.exists_nonneg
    refine isBigO_iff.mpr ⟨(C * 2 ^ (1 + 2 * ε) + 3) * 4 ^ ε, ?_⟩
    filter_upwards [tendsto_h_atTop.eventually hH.bound,
      tendsto_h_atTop.eventually ((tendsto_add_atTop_nat 1).eventually hH.bound),
      tendsto_h_atTop.eventually_gt_atTop 0] with N h1 h2 hk
    have hlow : (minLength (h N) : ℝ) ≤ N := Nat.cast_le.mpr (minLength_le_iff.mpr le_rfl)
    have hupp : (N : ℝ) ≤ minLength (h N + 1) := by
      refine Nat.cast_le.mpr (le_of_lt (not_le.mp fun hN => ?_))
      exact absurd (minLength_le_iff.mp hN) (by omega)
    have htwo := h_le_two_sqrt N
    generalize h N = k at *
    have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsq := Real.sq_sqrt hN
    have h0 := Real.sqrt_nonneg (N : ℝ)
    have hp : (0 : ℝ) ≤ (k : ℝ) ^ (1 + 2 * ε) := Real.rpow_nonneg hk0.le _
    push_cast at h2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hp] at h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN _)]
    have hsucc : ((k : ℝ) + 1) ^ (1 + 2 * ε) ≤ 2 ^ (1 + 2 * ε) * (k : ℝ) ^ (1 + 2 * ε) := by
      rw [← Real.mul_rpow (by norm_num) hk0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hlin : (k : ℝ) ≤ (k : ℝ) ^ (1 + 2 * ε) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk' (by linarith : (1 : ℝ) ≤ 1 + 2 * ε)
    have h2C : C * ((k : ℝ) + 1) ^ (1 + 2 * ε) ≤
        C * 2 ^ (1 + 2 * ε) * (k : ℝ) ^ (1 + 2 * ε) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsucc hC
    have hCC : C * (k : ℝ) ^ (1 + 2 * ε) ≤ C * 2 ^ (1 + 2 * ε) * (k : ℝ) ^ (1 + 2 * ε) :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (Real.one_le_rpow (by norm_num) (by positivity))) hp
    have habs : |(N : ℝ) - (k : ℝ) ^ 2| ≤ (C * 2 ^ (1 + 2 * ε) + 3) * (k : ℝ) ^ (1 + 2 * ε) := by
      rw [add_mul]
      have h1' := (abs_le.mp h1).1
      have h2' := (abs_le.mp h2).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hD : 0 ≤ C * 2 ^ (1 + 2 * ε) + 3 := by positivity
    have hdiv : |(k : ℝ) - Real.sqrt N| ≤ (C * 2 ^ (1 + 2 * ε) + 3) * (k : ℝ) ^ (2 * ε) := by
      refine le_of_mul_le_mul_right ?_ hk0
      calc |(k : ℝ) - Real.sqrt N| * k ≤ |(k : ℝ) - Real.sqrt N| * (k + Real.sqrt N) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |(N : ℝ) - (k : ℝ) ^ 2| := by
            rw [← abs_of_nonneg (add_nonneg hk0.le h0), ← abs_mul, ← abs_neg]
            congr 1
            linear_combination hsq
        _ ≤ _ := habs
        _ = _ := by rw [Real.rpow_add hk0, Real.rpow_one]; ring
    have hk4 : (k : ℝ) ^ (2 * ε) ≤ 4 ^ ε * (N : ℝ) ^ ε := by
      rw [← sq_rpow hk0.le, ← Real.mul_rpow (by norm_num) hN]
      refine Real.rpow_le_rpow (sq_nonneg _) ?_ hε
      calc (k : ℝ) ^ 2 ≤ (2 * Real.sqrt N) ^ 2 := pow_le_pow_left₀ hk0.le htwo 2
        _ = 4 * N := by rw [mul_pow, hsq]; norm_num
    rw [mul_assoc]
    exact hdiv.trans (mul_le_mul_of_nonneg_left hk4 hD)

/-- Problem 30 is equivalent to `minLength k = k ^ 2 + O(k ^ (1 + ε))` for every `ε > 0`. -/
theorem forall_isBigO_h_sub_sqrt_iff_minLength :
    (∀ ε > (0 : ℝ), (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      ∀ ε > (0 : ℝ), (fun k : ℕ => (minLength k : ℝ) - (k : ℝ) ^ 2) =O[atTop] fun k : ℕ => (k : ℝ) ^ (1 + ε) := by
  constructor
  · intro H ε hε
    have := (isBigO_h_sub_sqrt_iff_minLength (half_pos hε).le).mp (H _ (half_pos hε))
    rwa [mul_div_cancel₀ ε two_ne_zero] at this
  · intro H ε hε
    exact (isBigO_h_sub_sqrt_iff_minLength hε.le).mpr (H (2 * ε) (by positivity))

end ErdosSwarm.Erdos30
