import ErdosSwarm.Erdos30

/-!
# Erdős Problem 30: the Erdős–Turán upper bound
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- The Erdős–Turán window bound with width rounded up from `N ^ (3/4)`. -/
theorem card_le_sqrt_add_quarter_of_pos {A : Finset ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hq
  have hq4 : q ^ 4 = N := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hsqrt : Real.sqrt N = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set u : ℕ := ⌈q ^ 3⌉₊
  have hu1 : 1 ≤ u := Nat.ceil_pos.mpr (by positivity)
  have hu_ge : q ^ 3 ≤ u := Nat.le_ceil _
  have hu_lt : (u : ℝ) < q ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
  set k : ℝ := (A.card : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have window := window_bound hS hA hu1
  have hcast₁ : ((N + u - 1 : ℕ) : ℝ) = (N : ℝ) + u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast₂ : ((A.card + u - 1 : ℕ) : ℝ) = k + u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have window_real := Nat.cast_le (α := ℝ).mpr window
  push_cast [hcast₁, hcast₂] at window_real
  change k ^ 2 * u ≤ ((N : ℝ) + u - 1) * (k + u - 1) at window_real
  have hwidth : (N : ℝ) + u - 1 ≤ u * (q + 1) := by
    have := mul_le_mul_of_nonneg_left hu_ge (by linarith : 0 ≤ q)
    rw [← hq4]
    nlinarith only [this]
  have hkwidth : 0 ≤ k + u - 1 := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    linarith
  have hquadratic : k ^ 2 ≤ (q + 1) * (q ^ 3 + k) := by
    apply le_of_mul_le_mul_left _ hu_pos
    calc
      (u : ℝ) * k ^ 2 ≤ ((N : ℝ) + u - 1) * (k + u - 1) := by
        simpa only [mul_comm (u : ℝ) (k ^ 2)] using window_real
      _ ≤ (u * (q + 1)) * (k + u - 1) :=
        mul_le_mul_of_nonneg_right hwidth hkwidth
      _ ≤ u * ((q + 1) * (q ^ 3 + k)) := by
        rw [mul_assoc]
        gcongr
        linarith
  rw [hsqrt]
  by_contra! hlt
  have hd : 0 < k - (q ^ 2 + q + 1) := by linarith
  have hs : 0 < k + (q ^ 2 + q + 1) - (q + 1) := by
    linarith [show 0 < q ^ 2 by positivity]
  nlinarith only [hquadratic, mul_pos hd hs, sq_nonneg q]

/-- An eventual bound with coefficient one and additive constant one. -/
theorem card_le_sqrt_add_quarter :
    ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → IsSidon (A : Set ℕ) →
        (A.card : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN A hA hS
  exact card_le_sqrt_add_quarter_of_pos hN hA hS

theorem h_le_sqrt_add_two_mul (N : ℕ) (hN : 1 ≤ N) :
    (h N : ℝ) ≤ Real.sqrt N + 2 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  obtain ⟨A, hA, hS, hcard⟩ := exists_eq_h N
  have hbound := card_le_sqrt_add_quarter_of_pos hN hA hS
  rw [hcard] at hbound
  have hq : 1 ≤ (N : ℝ) ^ (4⁻¹ : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  linarith

theorem h_le_sqrt_add (N : ℕ) (hN : 1 ≤ N) :
    (h N : ℝ) ≤ Real.sqrt N + 3 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  have hq : 0 ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by positivity
  linarith [h_le_sqrt_add_two_mul N hN]

end ErdosSwarm.Erdos30
