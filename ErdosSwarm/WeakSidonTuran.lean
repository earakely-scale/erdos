import ErdosSwarm.WeakSidonEnergy

/-!
# An Erdős–Turán bound for weak Sidon sets

The window estimate in `weak_sidon_card_sq_mul_le` gives an explicit fourth-root
error term for the interval bound in `experiments/erdos530/upper-weak/NOTES.md`.
-/

namespace ErdosSwarm

/-- A weak Sidon subset of `[1, N]` has at most `√N + 3 N^(1/4) + 6` elements. -/
theorem weak_sidon_card_le_sqrt_add {A : Finset ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsWeakSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt N + 3 * (N : ℝ) ^ (4⁻¹ : ℝ) + 6 := by
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hq4 : q ^ 4 = N := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hsqrt : Real.sqrt N = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)

  set T : ℕ := ⌈q ^ 3⌉₊
  have hT1 : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  have hT1r : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT_lower : q ^ 3 ≤ T := Nat.le_ceil _
  have hT_upper : (T : ℝ) ≤ q ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hwidth : (N : ℝ) + T + 1 ≤ T * (q + 2) := by
    rw [← hq4]
    nlinarith only [mul_le_mul_of_nonneg_left hT_lower (by linarith : 0 ≤ q), hT1r]

  set k : ℝ := (A.card : ℝ)
  have window := Nat.cast_le (α := ℝ).mpr (weak_sidon_card_sq_mul_le A hS hT1 hA)
  push_cast at window
  have hquadratic : k ^ 2 ≤ (q + 2) * (q ^ 3 + 1 + 3 * k) := by
    apply le_of_mul_le_mul_right _ (by linarith only [hT1r] : (0 : ℝ) < T)
    calc
      k ^ 2 * T ≤ ((N : ℝ) + T + 1) * (T + 3 * k) := window
      _ ≤ (T * (q + 2)) * (q ^ 3 + 1 + 3 * k) :=
        mul_le_mul hwidth (add_le_add hT_upper le_rfl) (by positivity) (by positivity)
      _ = ((q + 2) * (q ^ 3 + 1 + 3 * k)) * T := by ring

  rw [hsqrt]
  by_contra! hlt
  -- Above the claimed bound, the quadratic increases by this positive product.
  have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < k + q ^ 2 by positivity)
  nlinarith only [hquadratic, hprod, sq_nonneg (q - 1), hq1, show 0 ≤ q ^ 3 by positivity]

end ErdosSwarm
