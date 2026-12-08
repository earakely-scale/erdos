import ErdosSwarm.Erdos28FirstMean
import ErdosSwarm.Erdos28MeshLimit

/-!
# From a lower representation mean to large prefixes for Erdős problem 28

Write `r(s)` for the ordered representation count of `s` in `A + A`. If every
level below `b` eventually bounds `(∑ s < X, r(s)) / X` from below, then for
`0 ≤ c` with `c² < 4b/π` some fixed mesh has a prefix above `c √n` at every
sufficiently large block width. Indeed, if all endpoints satisfied the envelope,
the mean at the last endpoint would be at most `c² · meshCoeff q / q`. The
quarter-circle limit makes this strictly smaller than an eventual lower bound.

For a cofinite basis with representation counts bounded by `M ≥ 1`, the lower
first mean from `Erdos28FirstMean` gives the threshold `(8 + 1/(3M))/π` for `c²`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- A lower first representation mean forces a dense endpoint for every large
block width. The mesh size depends only on `b` and `c`. -/
theorem exists_mesh_eventually_prefixCount_gt_of_sumRep_mean {b c : ℝ} (hc : 0 ≤ c)
    (hcb : c ^ 2 < 4 * b / Real.pi) :
    ∃ q : ℕ, 0 < q ∧ ∀ A : Set ℕ,
      (∀ d : ℝ, d < b → ∀ᶠ X : ℕ in atTop, d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X) →
      ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
        c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  have hgap : c ^ 2 * (Real.pi / 4) < b := by
    linarith only [(lt_div_iff₀ Real.pi_pos).mp hcb]
  obtain ⟨d, hcd, hdb⟩ := exists_between hgap
  obtain ⟨q, hq, hmesh⟩ := exists_meshCoeff_lt_mul hcd
  refine ⟨q, hq, ?_⟩
  intro A hmean
  have hqm : Tendsto (fun m : ℕ => q * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hq) tendsto_id
  filter_upwards [hqm.eventually (hmean d hdb), eventually_gt_atTop 0] with m hmean_m hm
  by_contra! hcap
  have hlow : d * ((q : ℝ) * m) ≤ ((∑ s ∈ range (q * m), sumRep A s : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using
      (le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hq hm) : (0 : ℝ) < ↑(q * m))).mp hmean_m
  linarith only [hlow, sum_sumRep_le_meshCoeff_of_prefix_le A q m hc hcap,
    mul_lt_mul_of_pos_right hmesh (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]

/-- Arbitrarily large prefixes exceed `c √n` for each squared coefficient
below `4b/π` when every level below `b` is an eventual lower first mean. -/
theorem frequently_prefixCount_gt_of_sumRep_mean (A : Set ℕ) {b c : ℝ}
    (hmean : ∀ d : ℝ, d < b →
      ∀ᶠ X : ℕ in atTop, d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X)
    (hc : 0 ≤ c) (hcb : c ^ 2 < 4 * b / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) := by
  obtain ⟨_, _, h⟩ := exists_mesh_eventually_prefixCount_gt_of_sumRep_mean hc hcb
  exact frequently_prefixCount_gt_of_eventually_endpoints (h A hmean)

/-- For a cofinite basis with ordered representation cap `M`, every squared
coefficient below `(8 + 1/(3M))/π` gives a dense endpoint on a fixed mesh. -/
theorem exists_mesh_eventually_prefixCount_gt_of_sumRep_cap {M : ℕ} (hM : 0 < M)
    {c : ℝ} (hc : 0 ≤ c) (hcb : c ^ 2 < (8 + 1 / (3 * (M : ℝ))) / Real.pi) :
    ∃ q : ℕ, 0 < q ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite → (∀ s, sumRep A s ≤ M) →
      ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
        c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  have hcoeff : 4 * (2 + 1 / (12 * (M : ℝ))) = 8 + 1 / (3 * (M : ℝ)) := by
    ring
  rw [← hcoeff] at hcb
  obtain ⟨q, hq, h⟩ := exists_mesh_eventually_prefixCount_gt_of_sumRep_mean hc hcb
  exact ⟨q, hq, fun A hA hcap => h A (fun _ hd => eventually_le_sumRep_mean_of_cap A hA hM hcap hd)⟩

/-- The cap-dependent prefix bound holds at arbitrarily large cutoffs. -/
theorem frequently_prefixCount_gt_of_sumRep_cap (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {M : ℕ} (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hcb : c ^ 2 < (8 + 1 / (3 * (M : ℝ))) / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) := by
  obtain ⟨_, _, h⟩ := exists_mesh_eventually_prefixCount_gt_of_sumRep_cap hM hc hcb
  exact frequently_prefixCount_gt_of_eventually_endpoints (h A hA hcap)

end ErdosSwarm.Erdos28
