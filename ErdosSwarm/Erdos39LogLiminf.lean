import ErdosSwarm.Erdos39SparsePrefix
import ErdosSwarm.Erdos530Spread

/-!
# Erdős's logarithmic liminf bound for Sidon sets

For any Sidon set of natural numbers, the count up to `x`, divided by `√x` and
multiplied by `√(log x)`, is at most eight for arbitrarily large `x`. At a sparse
four-adic prefix `x = 4^(m+j)`, the finite estimate saves a factor of `m+1` in
the squared count, while `log x ≤ 2m log 4`.

Formal Conjectures #1191 attributes the bound to Erdős and refers to Halberstam
and Roth, *Sequences*, vol. I (1966). The #158 Sidon variants cite Erdős, Sárközy
and Sós, *On Sum Sets of Sidon Sets, I* (1994). Their prefix in the pinned
statement is `A ∩ Iio x`. Translating by one identifies this prefix exactly with
the positive prefix of the translated Sidon set.
-/

namespace ErdosSwarm.Erdos39

open Filter Real Set

/-- Every Sidon set has arbitrarily large positive prefixes with logarithmically
normalized count at most eight. -/
theorem frequently_log_prefix_le_eight (A : Set ℕ) (hA : IsSidon A) :
    ∃ᶠ x : ℕ in atTop, (A ∩ Icc 1 x).ncard / sqrt x * sqrt (log x) ≤ 8 := by
  rw [frequently_atTop]
  intro m
  obtain ⟨j, hj, hsparse⟩ := exists_sparse_pow_four_prefix A hA m
  let x : ℕ := 4 ^ (m + j)
  let k : ℝ := (A ∩ Icc 1 x).ncard
  refine ⟨x, (Nat.le_add_right m j).trans (Nat.lt_pow_self (by decide : 1 < 4)).le, ?_⟩
  have hx : 0 < (x : ℝ) := by dsimp [x]; positivity
  have hcount : ((m : ℝ) + 1) * k ^ 2 ≤ 16 * x := by
    dsimp only [k, x]
    exact_mod_cast hsparse
  have hfour : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : log x ≤ 4 * ((m : ℝ) + 1) := calc
    log x = ((m : ℝ) + j) * log 4 := by simp [x, log_pow]
    _ ≤ ((m : ℝ) + j) * 2 := mul_le_mul_of_nonneg_left hfour (by positivity)
    _ ≤ 4 * ((m : ℝ) + 1) := by
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith
  change k / sqrt x * sqrt (log x) ≤ 8
  rw [div_mul_eq_mul_div, div_le_iff₀ (sqrt_pos.mpr hx)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (log_natCast_nonneg x), sq_sqrt hx.le]
  calc
    _ ≤ k ^ 2 * (4 * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ ≤ _ := by linarith only [hcount]

/-- Translating by one takes the prefix below `x`, including zero, bijectively
onto the translated set's prefix in `[1,x]`. -/
theorem ncard_shift_one_inter_Icc (A : Set ℕ) (x : ℕ) :
    (((fun n : ℕ => 1 + n) '' A) ∩ Icc 1 x).ncard = (A ∩ Iio x).ncard := by
  have hpre : (fun n : ℕ => 1 + n) ⁻¹' Icc 1 x = Iio x := by
    ext n
    change (1 ≤ 1 + n ∧ 1 + n ≤ x) ↔ n < x
    omega
  rw [← image_inter_preimage, hpre, ncard_image_of_injective _ (add_right_injective 1)]

/-- The same bound for prefixes below `x`, in the normalization of #158. -/
theorem frequently_log_Iio_le_eight (A : Set ℕ) (hA : IsSidon A) :
    ∃ᶠ x : ℕ in atTop,
      (A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ) * sqrt (log x) ≤ 8 := by
  apply (frequently_log_prefix_le_eight _ (Erdos530.isSidon_image_add_left 1 hA)).mono
  intro x hx
  rw [ncard_shift_one_inter_Icc] at hx
  simpa only [neg_div, rpow_neg (Nat.cast_nonneg x), ← sqrt_eq_rpow, ← div_eq_mul_inv] using hx

/-- The extended-real logarithmic liminf in #1191 is at most eight. -/
theorem liminf_log_Icc_le_eight (A : Set ℕ) (hA : IsSidon A) :
    liminf (fun x : ℕ => ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
      ENNReal.ofReal 8 := by
  apply liminf_le_of_frequently_le'
  exact (frequently_log_prefix_le_eight A hA).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (by simpa only [← sqrt_eq_rpow] using hx)

/-- The extended-real logarithmic liminf in #158 is at most eight. -/
theorem liminf_log_Iio_le_eight (A : Set ℕ) (hA : IsSidon A) :
    liminf (fun x : ℕ => ENNReal.ofReal
      ((A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
      ENNReal.ofReal 8 := by
  apply liminf_le_of_frequently_le'
  exact (frequently_log_Iio_le_eight A hA).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (by simpa only [← sqrt_eq_rpow] using hx)

/-- Removing the divergent logarithmic factor gives real liminf zero. -/
theorem liminf_Iio_eq_zero (A : Set ℕ) (hA : IsSidon A) :
    liminf (fun x : ℕ => (A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ)) atTop = 0 := by
  let f (x : ℕ) : ℝ := (A ∩ Iio x).ncard * (x : ℝ) ^ (-1 / 2 : ℝ)
  have hnonneg (x : ℕ) : 0 ≤ f x := by dsimp [f]; positivity
  have hgrows : Tendsto (fun x : ℕ => sqrt (log x)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ᶠ x : ℕ in atTop, f x ≤ ε := by
    refine ((frequently_log_Iio_le_eight A hA).and_eventually
      (hgrows.eventually_ge_atTop (8 / ε))).mono ?_
    intro x ⟨hx, hlog⟩
    have h : f x * (8 / ε) ≤ 8 := (mul_le_mul_of_nonneg_left hlog (hnonneg x)).trans hx
    rw [← mul_div_assoc, div_le_iff₀ hε] at h
    linarith only [h]
  change liminf f atTop = 0
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun ε hε =>
      liminf_le_of_frequently_le (hsmall ε hε) (isBoundedUnder_of ⟨0, hnonneg⟩)
  · exact le_liminf_of_le (.of_frequently_le (hsmall 1 zero_lt_one)) (.of_forall hnonneg)

end ErdosSwarm.Erdos39
