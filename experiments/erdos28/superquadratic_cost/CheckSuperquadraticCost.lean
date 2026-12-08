import ErdosSwarm

/-! First-mean gaps at individual cutoffs, and cost divergence along cutoff sequences. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise Topology

variable (W : ℕ → ℝ) (hW : ∀ r, 0 ≤ W r)
  (hgrowth : Tendsto (fun r : ℕ => W r / (r : ℝ) ^ 2) atTop atTop)
  (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (X : ℕ → ℕ) (hX : Tendsto X atTop atTop)
  (hfirst : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j) atTop (𝓝 2))

example (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ N : ℕ in atTop, (∑ s ∈ range N, W (sumRep A s)) / N ≤ K →
        2 + η ≤ ((∑ s ∈ range N, sumRep A s : ℕ) : ℝ) / N :=
  exists_first_mean_gap_of_superquadratic_cost_mean_le W hW hgrowth K

example : Tendsto (fun j => (∑ s ∈ range (X j), W (sumRep A s)) / X j) atTop atTop :=
  tendsto_superquadratic_cost_mean_of_first_mean_tendsto_two W hW hgrowth A hA X hX hfirst

example (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ N : ℕ in atTop,
        (∑ s ∈ range N, (sumRep A s : ℝ) ^ 2 * Real.log (1 + sumRep A s)) / N ≤ K →
          2 + η ≤ ((∑ s ∈ range N, sumRep A s : ℕ) : ℝ) / N :=
  exists_first_mean_gap_of_sq_log_mean_le K

example : Tendsto (fun j => (∑ s ∈ range (X j),
    (sumRep A s : ℝ) ^ 2 * Real.log (1 + sumRep A s)) / X j) atTop atTop :=
  tendsto_sq_log_mean_of_first_mean_tendsto_two A hA X hX hfirst

-- The logarithmic weight grows more slowly than every higher fixed power.
example {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 * Real.log (1 + r) / (r : ℝ) ^ (2 + δ))
      atTop (𝓝 0) := by
  have hpower : Tendsto (fun r : ℕ => (r : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsum := (Real.tendsto_log_nat_add_one_sub_log.div_atTop hpower).add hlog
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  simp only [Function.comp_apply, ← add_div, sub_add_cancel, Real.rpow_add hrpos, Real.rpow_two,
    mul_div_mul_left _ _ (pow_ne_zero 2 hrpos.ne'), add_comm (1 : ℝ)]

-- Apply the general results to the ordinary cubic moments, summing in ℕ.
private theorem cubic_superquadratic :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 3 / (r : ℝ) ^ 2) atTop atTop := by
  refine (tendsto_natCast_atTop_atTop (R := ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  simp [pow_succ (r : ℝ) 2, mul_comm ((r : ℝ) ^ 2), hr.ne']

example (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ N : ℕ in atTop, ((∑ s ∈ range N, sumRep A s ^ 3 : ℕ) : ℝ) / N ≤ K →
        2 + η ≤ ((∑ s ∈ range N, sumRep A s : ℕ) : ℝ) / N := by
  simpa only [Nat.cast_sum, Nat.cast_pow] using
    exists_first_mean_gap_of_superquadratic_cost_mean_le (fun r => (r : ℝ) ^ 3)
      (fun r => by positivity) cubic_superquadratic K

example : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s ^ 3 : ℕ) : ℝ) / X j)
    atTop atTop := by
  simpa only [Nat.cast_sum, Nat.cast_pow] using
    tendsto_superquadratic_cost_mean_of_first_mean_tendsto_two (fun r => (r : ℝ) ^ 3)
      (fun r => by positivity) cubic_superquadratic A hA X hX hfirst

#print axioms exists_first_mean_gap_of_superquadratic_cost_mean_le
#print axioms tendsto_superquadratic_cost_mean_of_first_mean_tendsto_two
#print axioms exists_first_mean_gap_of_sq_log_mean_le
#print axioms tendsto_sq_log_mean_of_first_mean_tendsto_two
