import ErdosSwarm.Erdos30

/-!
# Erdős Problem 30: the Erdős–Turán bound `h N ≤ √N + 3 N^{1/4}`
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

theorem h_le_sqrt_add (N : ℕ) (hN : 1 ≤ N) :
    (h N : ℝ) ≤ Real.sqrt N + 3 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  obtain ⟨F, hF, hS, hc⟩ := exists_eq_h N
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hq
  have hq4 : q ^ 4 = N := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hsqrt : Real.sqrt N = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  rw [hsqrt]
  set u : ℕ := ⌈q ^ 3⌉₊ with hu
  have hu1 : 1 ≤ u := Nat.ceil_pos.mpr (by positivity)
  have hu_ge : q ^ 3 ≤ u := Nat.le_ceil _
  have hu_lt : (u : ℝ) < q ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have w := window_bound hS hF hu1
  rw [hc] at w
  have w2 : h N ^ 2 * u ≤ (N + u) * (h N + u) :=
    w.trans (Nat.mul_le_mul (by omega) (by omega))
  have wr : ((h N : ℝ)) ^ 2 * u ≤ (q ^ 4 + u) * (h N + u) := by
    rw [hq4]; exact_mod_cast w2
  set k : ℝ := (h N : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu1
  have h4 : q ^ 4 ≤ q * u := by nlinarith [pow_pos (by linarith : (0:ℝ) < q) 3]
  have h5 : k ^ 2 * u ≤ u * ((q + 1) * (k + u)) := by
    refine wr.trans ?_
    have : (q ^ 4 + u) ≤ u * (q + 1) := by nlinarith
    nlinarith
  have h6 : k ^ 2 ≤ (q + 1) * (k + u) := by
    have : u * k ^ 2 ≤ u * ((q + 1) * (k + u)) := by linarith
    exact le_of_mul_le_mul_left this hu0
  have h7 : k ^ 2 ≤ (q + 1) * k + (q ^ 4 + q ^ 3 + q + 1) := by nlinarith
  by_contra hlt
  rw [not_le] at hlt
  have hd : 0 < k - (q ^ 2 + 3 * q) := by linarith
  have hs : 0 < k + (q ^ 2 + 3 * q) - (q + 1) := by nlinarith
  nlinarith [mul_pos hd hs]

end ErdosSwarm.Erdos30
