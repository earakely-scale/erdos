import ErdosSwarm.Erdos28PowerMoments

/-!
# Superquadratic costs of ordered representations

Write `r` for the number of ordered representations of a sum. For a threshold
`R ≥ 1`, the auxiliary cost `max R r * r` dominates `2R + r(r - 2)` at
`r ≥ 2`. The accepted comparison with weighted excess therefore gives it
an eventual mean of at least `2R + 1/4` for every cofinite additive basis.

For a mean cost bound `K`, take `B = 8 max(1,K)`. Since `W(r)/r²` tends
to infinity, we can choose `R` so that `r² ≤ W(r)/B` above `R`. Below
`R` the auxiliary cost is exactly `R * r`. Its lower bound then forces
a first mean of at least `2 + 1/(8R)` at each sufficiently large cutoff
where the mean of `W` is at most `K`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

private theorem eventually_le_max_mul_mean (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {R : ℕ} (hR : 1 ≤ R) :
    ∀ᶠ X : ℕ in atTop, 2 * (R : ℝ) + 1 / 4 ≤
      ((∑ s ∈ range X, max R (sumRep A s) * sumRep A s : ℕ) : ℝ) / X := by
  let f (r : ℕ) := max R r * r
  have hscalar (r : ℕ) : 2 * R + 1 * (r * (r - 2)) ≤
      f r + (if r = 0 then 2 * R else 0) + (if Odd r then R else 0) := by
    by_cases hr : 2 ≤ r
    · calc
        _ ≤ 2 * max R r + max R r * (r - 2) := by
          rw [one_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left 2 (le_max_left R r))
            (Nat.mul_le_mul_right _ (le_max_right R r))
        _ = f r := by
          rw [Nat.mul_comm 2, ← Nat.mul_add, show 2 + (r - 2) = r by omega]
        _ ≤ _ := by omega
    · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · simp [f]
      · simp [f, max_eq_left hR, two_mul]
  apply eventually_le_sumRep_mean_of_comparison A hA f
    (fun r => Nat.le_mul_of_pos_left r (hR.trans (le_max_left R r))) (2 * R) 1 1 R
  · intro X
    simpa only [one_mul] using sum_excess_comparison A X (2 * R) 1 R f hscalar
  · push_cast
    linarith

/-- A bounded mean of a nonnegative superquadratic cost forces a positive
first-mean gap. The gap depends only on the cost and its bound. -/
theorem exists_first_mean_gap_of_superquadratic_cost_mean_le
    (W : ℕ → ℝ) (hW : ∀ r, 0 ≤ W r)
    (hgrowth : Tendsto (fun r : ℕ => W r / (r : ℝ) ^ 2) atTop atTop) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, (∑ s ∈ range X, W (sumRep A s)) / X ≤ K →
        2 + η ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  let B := 8 * max 1 K
  have hB : 0 < B := by dsimp [B]; linarith only [le_max_left 1 K]
  have hKB : K / B ≤ 1 / 8 := by
    apply (div_le_iff₀ hB).2
    dsimp [B]
    linarith only [le_max_right 1 K]
  obtain ⟨R, htail⟩ := eventually_atTop.mp
    ((hgrowth.eventually_ge_atTop B).and (eventually_ge_atTop (1 : ℕ)))
  have hR := (htail R le_rfl).2
  have hRpos : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hpoint (r : ℕ) : ((max R r * r : ℕ) : ℝ) ≤ R * (r : ℝ) + W r / B := by
    rcases le_or_gt r R with hr | hr
    · rw [max_eq_left hr, Nat.cast_mul]
      exact le_add_of_nonneg_right (div_nonneg (hW r) hB.le)
    · rw [max_eq_right hr.le, Nat.cast_mul]
      have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hlarge := (le_div_iff₀ (sq_pos_of_pos hrpos)).mp (htail r hr.le).1
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      exact (le_div_iff₀ hB).2 (by simpa only [sq, mul_comm B] using hlarge)
  refine ⟨(1 / 8 : ℝ) / R, div_pos (by norm_num) hRpos, fun A hA => ?_⟩
  filter_upwards [eventually_le_max_mul_mean A hA hR] with X hlow hK
  have hupper : ((∑ s ∈ range X, max R (sumRep A s) * sumRep A s : ℕ) : ℝ) / X ≤
      R * (((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X) +
        ((∑ s ∈ range X, W (sumRep A s)) / X) / B := calc
    _ ≤ (∑ s ∈ range X, (R * (sumRep A s : ℝ) + W (sumRep A s) / B)) / X := by
      rw [Nat.cast_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun s _ => hpoint (sumRep A s))
        (Nat.cast_nonneg X)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_div, Nat.cast_sum]; ring
  have hsmall := (div_le_div_of_nonneg_right hK hB.le).trans hKB
  have hgap : (1 / 8 : ℝ) / R ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X - 2 :=
    (div_le_iff₀ hRpos).2 (by linarith only [hlow, hupper, hsmall])
  linarith only [hgap]

/-- Along cutoffs tending to infinity where the first means tend to two,
the means of every nonnegative superquadratic cost tend to infinity. -/
theorem tendsto_superquadratic_cost_mean_of_first_mean_tendsto_two
    (W : ℕ → ℝ) (hW : ∀ r, 0 ≤ W r)
    (hgrowth : Tendsto (fun r : ℕ => W r / (r : ℝ) ^ 2) atTop atTop)
    (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (X : ℕ → ℕ) (hX : Tendsto X atTop atTop)
    (hfirst : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j)
      atTop (𝓝 2)) :
    Tendsto (fun j => (∑ s ∈ range (X j), W (sumRep A s)) / X j) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨η, hη, hgap⟩ := exists_first_mean_gap_of_superquadratic_cost_mean_le W hW hgrowth K
  filter_upwards [hX.eventually (hgap A hA), hfirst.eventually_lt_const (lt_add_of_pos_right 2 hη)]
    with j hj hsmall
  exact (lt_of_not_ge fun hK => (not_le_of_gt hsmall) (hj hK)).le

private theorem sq_log_nonneg (r : ℕ) : 0 ≤ (r : ℝ) ^ 2 * Real.log (1 + r) :=
  mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) r]))

private theorem sq_log_superquadratic :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 * Real.log (1 + r) / (r : ℝ) ^ 2) atTop atTop := by
  have hshift : Tendsto (fun r : ℕ => 1 + (r : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
  refine (Real.tendsto_log_atTop.comp hshift).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  simp [mul_comm ((r : ℝ) ^ 2), hr.ne']

/-- The logarithmic weight `r² log(1+r)` already forces a gap at every
sufficiently large cutoff with bounded mean cost. -/
theorem exists_first_mean_gap_of_sq_log_mean_le (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop,
        (∑ s ∈ range X, (sumRep A s : ℝ) ^ 2 * Real.log (1 + sumRep A s)) / X ≤ K →
          2 + η ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X :=
  exists_first_mean_gap_of_superquadratic_cost_mean_le _ sq_log_nonneg sq_log_superquadratic K

/-- The mean of `r² log(1+r)` diverges along cutoffs whose first means tend to two. -/
theorem tendsto_sq_log_mean_of_first_mean_tendsto_two
    (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (X : ℕ → ℕ) (hX : Tendsto X atTop atTop)
    (hfirst : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j)
      atTop (𝓝 2)) :
    Tendsto (fun j => (∑ s ∈ range (X j),
      (sumRep A s : ℝ) ^ 2 * Real.log (1 + sumRep A s)) / X j) atTop atTop :=
  tendsto_superquadratic_cost_mean_of_first_mean_tendsto_two _ sq_log_nonneg sq_log_superquadratic
    A hA X hX hfirst

end ErdosSwarm.Erdos28
