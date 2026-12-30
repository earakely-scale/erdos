import ErdosSwarm.Erdos39GapSumTuran

/-!
# A uniform quadratic lower bound for sums of Sidon gaps (Erdős Problem 39)

For every `c < 1` there is a threshold `k₀` such that any `k ≥ k₀` consecutive gaps of an infinite
Sidon set add up to at least `c k ^ 2`. The threshold does not depend on where the gaps start. This
is the asymptotic form of `le_sqrt_add_rpow_nth_add_sub_nth_of_isSidon`.
-/

namespace ErdosSwarm.Erdos39

open Filter

/-- For `c < 1` and all large `k`, any `k` consecutive gaps of an infinite Sidon set add up to at
least `c k ^ 2`, uniformly in the starting index `n`. -/
theorem eventually_forall_mul_sq_le_nth_add_sub_nth_of_isSidon {A : Set ℕ} (hA : IsSidon A)
    (hi : A.Infinite) {c : ℝ} (hc : c < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      c * (k : ℝ) ^ 2 ≤ ((Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = √c := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg c
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]
    linarith
  have hcs : c ≤ s ^ 2 := by
    rcases le_total 0 c with h | h
    · rw [hs, Real.sq_sqrt h]
    · exact h.trans (sq_nonneg s)
  have hδ : 0 < (1 - s) ^ 2 := pow_pos (sub_pos.mpr hs1) 2
  filter_upwards [eventually_gt_atTop ⌈8 / (1 - s) ^ 2⌉₊] with k hk n
  have hk8 : 8 < (1 - s) ^ 2 * k := by
    have h := (Nat.le_ceil _).trans_lt (Nat.cast_lt (α := ℝ).mpr hk)
    rwa [div_lt_iff₀ hδ, mul_comm] at h
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt hk)
  by_contra! hlt
  have h := le_sqrt_add_rpow_nth_add_sub_nth_of_isSidon hA hi n k
  generalize Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n = g at h hlt
  push_cast at h
  have hg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
  have hroot : √((g : ℝ) + 1) ≤ s * k + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcs (sq_nonneg (k : ℝ)), mul_nonneg hs0 (by positivity :
      (0 : ℝ) ≤ k)]
  have hquarter : ((g : ℝ) + 1) ^ (4⁻¹ : ℝ) ≤ (1 - s) * k / 2 := by
    have e : ((g : ℝ) + 1) ^ (4⁻¹ : ℝ) = √√((g : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hg]
      norm_num
    rw [e, Real.sqrt_le_left (by nlinarith)]
    refine hroot.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hk8.le (by positivity : (0 : ℝ) ≤ k),
      mul_le_mul_of_nonneg_right hs1.le (by positivity : (0 : ℝ) ≤ k)]
  have h2 : (1 - s) * k ≤ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hs1).le]

end ErdosSwarm.Erdos39
