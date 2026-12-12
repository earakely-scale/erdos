import ErdosSwarm.Erdos28DigitCarryMixture

/-!
# The variance of the incoming carry mixture for Erdős #28

The sum of squared deviations is minimized at the equal mixture for every
choice of center. The cross term vanishes because the two lists of cyclic
pair counts differ by a rotation. For a proper alphabet containing zero and
one, the equal mixture is nonconstant by `digitResidueMixture_nonconstant`.
Twice that mixture takes integer values, which gives an explicit lower bound.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset

private theorem sum_cyclic_predecessor (q : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range q, f ((r + q - 1) % q) = ∑ r ∈ range q, f r := by
  cases q with
  | zero => simp
  | succ q =>
    rw [sum_range_succ' (fun r => f ((r + (q + 1) - 1) % (q + 1))), sum_range_succ f]
    congr 1
    · apply sum_congr rfl
      intro r hr
      rw [show r + 1 + (q + 1) - 1 = r + (q + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show r < q + 1 from (mem_range.mp hr).trans (Nat.lt_succ_self q))]
    · simp

/-- The equal carry mixture minimizes the sum of squared deviations about any center.
The exact excess is quadratic in the displacement of the carry weight from one half. -/
theorem digitResidueMixture_variance_eq (q : ℕ) (D : Finset ℕ) (θ c : ℝ) :
    ∑ r ∈ range q, (digitResidueMixture q D θ r - c) ^ 2 =
      (∑ r ∈ range q, (digitResidueMixture q D (1 / 2) r - c) ^ 2) +
      (θ - 1 / 2) ^ 2 * ∑ r ∈ range q,
        (((digitResiduePairs q D r).card : ℝ) -
          (digitResiduePairs q D ((r + q - 1) % q)).card) ^ 2 := by
  let P (r : ℕ) : ℝ := (digitResiduePairs q D r).card
  let pred (r : ℕ) := (r + q - 1) % q
  have expand (r : ℕ) :
      (digitResidueMixture q D θ r - c) ^ 2 =
        (digitResidueMixture q D (1 / 2) r - c) ^ 2 +
        (θ - 1 / 2) ^ 2 * (P r - P (pred r)) ^ 2 +
        (θ - 1 / 2) * ((P r - c) ^ 2 - (P (pred r) - c) ^ 2) := by
    dsimp only [digitResidueMixture, P, pred]
    ring
  have rotate : ∑ r ∈ range q, (P (pred r) - c) ^ 2 = ∑ r ∈ range q, (P r - c) ^ 2 :=
    sum_cyclic_predecessor q (fun r => (P r - c) ^ 2)
  simp_rw [expand]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, rotate,
    sub_self, mul_zero, add_zero]

private theorem sum_pairwise_sq (q : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range q, ∑ j ∈ range q, (f i - f j) ^ 2 =
      2 * (q * (∑ i ∈ range q, (f i) ^ 2) - (∑ i ∈ range q, f i) ^ 2) := by
  have row (i : ℕ) : ∑ j ∈ range q, (f i - f j) ^ 2 =
      q * (f i) ^ 2 - 2 * f i * (∑ j ∈ range q, f j) + ∑ j ∈ range q, (f j) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum]
  simp_rw [row]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul]
  ring

/-- A nonconstant list of integers has total squared deviation at least
`(q - 1) / q` about any real center. The indicator of one level distinguishes only
pairs whose integer values are at distance at least one. -/
private theorem int_sq_deviation (q : ℕ) (f : ℕ → ℤ) {r s : ℕ}
    (hr : r < q) (hs : s < q) (hne : f r ≠ f s) (c : ℝ) :
    (q : ℝ) - 1 ≤ q * ∑ i ∈ range q, ((f i : ℝ) - c) ^ 2 := by
  let indicator (i : ℕ) : ℝ := if f i = f r then 1 else 0
  let level := (range q).filter (fun i => f i = f r)
  have level_pos : 1 ≤ level.card := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr hr, rfl⟩⟩
  have level_lt : level.card < q := by
    rw [← card_range q]
    apply card_lt_card
    apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
    exact ⟨s, mem_range.mpr hs, fun h => hne (mem_filter.mp h).2.symm⟩
  have sum_indicator : ∑ i ∈ range q, indicator i = (level.card : ℝ) := by simp [indicator, level]
  have sum_indicator_sq : ∑ i ∈ range q, (indicator i) ^ 2 = (level.card : ℝ) := by
    convert sum_indicator using 1
    apply sum_congr rfl
    intro i _
    by_cases h : f i = f r <;> simp [indicator, h]
  have compare (i j : ℕ) :
      (indicator i - indicator j) ^ 2 ≤ (((f i : ℝ) - c) - ((f j : ℝ) - c)) ^ 2 := by
    rw [sub_sub_sub_cancel_right]
    by_cases h : f i = f j
    · simp [indicator, h]
    · have hunit : 1 ≤ ((f i : ℝ) - (f j : ℝ)) ^ 2 := by
        rw [one_le_sq_iff_one_le_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
      apply le_trans _ hunit
      by_cases hi : f i = f r <;> by_cases hj : f j = f r <;> norm_num [indicator, hi, hj]
  have hp := sum_le_sum (s := range q) (fun i _ =>
    sum_le_sum (s := range q) (fun j _ => compare i j))
  rw [sum_pairwise_sq q indicator, sum_indicator, sum_indicator_sq,
    sum_pairwise_sq q (fun i => (f i : ℝ) - c)] at hp
  have h₁ : (1 : ℝ) ≤ level.card := by exact_mod_cast level_pos
  have h₂ : (level.card : ℝ) + 1 ≤ q := by exact_mod_cast level_lt
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
    sq_nonneg (∑ i ∈ range q, ((f i : ℝ) - c))]

/-- For a proper alphabet containing zero and one, every carry weight has a
uniform positive total squared deviation about every real center. -/
theorem digitResidueMixture_variance_lower {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) (h1 : 1 ∈ D) (hproper : D ≠ range q) (θ c : ℝ) :
    ((q : ℝ) - 1) / (4 * q) ≤ ∑ r ∈ range q, (digitResidueMixture q D θ r - c) ^ 2 := by
  let f (r : ℕ) : ℤ :=
    ((digitResiduePairs q D r).card : ℤ) + (digitResiduePairs q D ((r + q - 1) % q)).card
  have twice (r : ℕ) : (f r : ℝ) = 2 * digitResidueMixture q D (1 / 2) r := by
    dsimp only [f, digitResidueMixture]
    push_cast
    ring
  obtain ⟨r, hr, s, hs, hne⟩ := digitResidueMixture_nonconstant hq hD h0 h1 hproper
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  have hdiff : f r ≠ f s := by
    intro heq
    have h := congrArg (fun z : ℤ => (z : ℝ)) heq
    rw [twice, twice] at h
    exact hne (by linarith)
  have hbound := int_sq_deviation q f hr hs hdiff (2 * c)
  have scale : ∑ i ∈ range q, ((f i : ℝ) - 2 * c) ^ 2 =
      4 * ∑ i ∈ range q, (digitResidueMixture q D (1 / 2) i - c) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [twice]
    ring
  rw [scale] at hbound
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ ∑ i ∈ range q, (digitResidueMixture q D (1 / 2) i - c) ^ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbound]
    _ ≤ _ := by
      rw [digitResidueMixture_variance_eq q D θ c]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

end ErdosSwarm.Erdos28Windows
