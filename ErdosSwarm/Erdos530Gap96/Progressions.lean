import ErdosSwarm.Erdos530Gap78.GraphSize
import ErdosSwarm.Erdos530Gap96.Data

/-!
# Ordered three-term progressions in a terminal graph for Erdős #530

Section 2 of `experiments/erdos530/upper-deletion-sharper/NOTES.md` bounds the ordered
solutions of `v + w = 2a` on the full live set. Cauchy–Schwarz over the midpoints bounds
their count in terms of additive energy. The degree bound and the edge-free quadruple
census control that energy in the refinement of the Sidon containers of
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (sumReps sum_sq_sumReps_le_card_sumEqualities
  card_sumEqualities_le sum_sq_differenceStarts_le card_additiveQuadruples_le_edgeFree_add)

noncomputable section

set_option exponentiation.threshold 1024

/-- Summing the ordered representations of twice each midpoint includes the constant
progression at every vertex. -/
theorem progCount_eq_sum (U : Finset ℕ) :
    progCount U = ∑ a ∈ U, sumReps U (2 * a) := by
  simp only [progCount, sumReps, card_eq_sum_ones, sum_filter, sum_product]
  calc
    _ = ∑ v ∈ U, ∑ a ∈ U, ∑ w ∈ U, if v + w = 2 * a then 1 else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Cauchy–Schwarz on the distinct sums `2a`, followed by the positive-difference
energy estimate. That estimate counts pairs of progressions with common midpoint using
`sum_choose_two_progressionStarts_le`. The quadruples are sorted and have four distinct entries. -/
theorem progCount_sq_le_of_mem_le {U : Finset ℕ} {M : ℕ} (hD : ∀ a ∈ U, a ≤ M) :
    progCount U ^ 2 ≤ U.card *
      (2 * U.card ^ 2 + 4 * U.card + 12 * (additiveQuadruples U).card) := by
  rw [progCount_eq_sum]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
  calc
    ∑ a ∈ U, sumReps U (2 * a) ^ 2 ≤ ∑ j ∈ range (2 * M + 1), sumReps U j ^ 2 := by
      rw [← sum_image (g := fun a : ℕ => 2 * a) (f := fun j => sumReps U j ^ 2)
        (fun a _ b _ h => by dsimp at h; omega)]
      apply sum_le_sum_of_subset
      rintro j hj
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (by have := hD a ha; omega)
    _ ≤ _ := by
      have henergy := (sum_sq_sumReps_le_card_sumEqualities U (2 * M + 1)).trans
        (card_sumEqualities_le U hD)
      have hdiff := sum_sq_differenceStarts_le U M
      have hpairs : 2 * U.card.choose 2 ≤ U.card ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (show 2 * (U.card * (U.card - 1) / 2) ≤ U.card * (U.card - 1) by omega).trans
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      omega

/-- The progression energy estimate for a subset of the positive interval host. -/
theorem progCount_sq_le {U : Finset ℕ} {M : ℕ} (hU : U ⊆ host M) :
    progCount U ^ 2 ≤ U.card *
      (2 * U.card ^ 2 + 4 * U.card + 12 * (additiveQuadruples U).card) :=
  progCount_sq_le_of_mem_le fun _ ha => (mem_Icc.mp (hU ha)).2

open scoped Classical in
/-- **W2.** The progression bound `P` on all of `U` (§2, energy identity and Cauchy–Schwarz). -/
theorem prog_bound {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) :
    (progCount U : ℝ) ≤ progBound (Real.sqrt M) := by
  classical
  let m := Real.sqrt M
  let L : ℝ := level96
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hA : 0 ≤ width := by norm_num [width]
  have hL1 : 1 ≤ L := by norm_num [L, level96]
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLm : L ^ 2 ≤ m := le_trans (by norm_num [L, level96]) hm
  -- Every edge-containing quadruple is a completion of an adjacent pair and a vertex.
  have hedges : (adjacentPairs G U).card ≤ U.card * level96 := calc
    _ = ∑ v ∈ U, (U.filter (G.Adj v)).card := by
      simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ U, level96 := sum_le_sum hdeg
    _ = _ := by simp
  have he : ((adjacentPairs G U).card : ℝ) ≤ (U.card : ℝ) * L := by
    dsimp only [L]
    exact_mod_cast hedges
  have hfree : ((edgeFreeQuadruples G U).card : ℝ) ≤ width * m * L ^ 3 := by
    have h : L ^ 3 + 8 * L ^ 2 ≤ 4 * L ^ 3 := by norm_num [L, level96]
    change 4 * _ ≤ width * m * (L ^ 3 + 8 * L ^ 2) at hquads
    nlinarith only [hquads, mul_le_mul_of_nonneg_left h (mul_nonneg hA hm0)]
  have hall : ((additiveQuadruples U).card : ℝ) ≤
      (width + 3 * width ^ 2) * (m ^ 2 * L) := calc
    _ ≤ (edgeFreeQuadruples G U).card + 3 * ((adjacentPairs G U).card * (U.card : ℝ)) := by
      exact_mod_cast card_additiveQuadruples_le_edgeFree_add G U
    _ ≤ width * m * L ^ 3 + 3 * (((width * m) * L) * (width * m)) := by
      gcongr
      exact he.trans (mul_le_mul_of_nonneg_right hn hL0)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hLm (mul_nonneg (mul_nonneg hA hm0) hL0)]
  -- Bound the energy by 39 A² m² L and take the square root of |U| times this bound.
  have hm2 : m ^ 2 ≤ m ^ 2 * L := le_mul_of_one_le_right (sq_nonneg _) hL1
  have hm2' : m ≤ m ^ 2 * L :=
    (show m ≤ m ^ 2 by nlinarith only [mul_nonneg hm0 (sub_nonneg.mpr hm1)]).trans hm2
  have hn2 : (U.card : ℝ) ^ 2 ≤ width ^ 2 * (m ^ 2 * L) := calc
    _ ≤ (width * m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
    _ = width ^ 2 * m ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)
  have henergy : 2 * (U.card : ℝ) ^ 2 + 4 * U.card + 12 * (additiveQuadruples U).card ≤
      39 * width ^ 2 * (m ^ 2 * L) := calc
    _ ≤ 2 * (width ^ 2 * (m ^ 2 * L)) + 4 * (width * (m ^ 2 * L)) +
        12 * ((width + 3 * width ^ 2) * (m ^ 2 * L)) := by
      gcongr
      exact hn.trans (mul_le_mul_of_nonneg_left hm2' hA)
    _ = (38 * width ^ 2 + 16 * width) * (m ^ 2 * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [width]) (mul_nonneg (sq_nonneg _) hL0)
  have hP : (progCount U : ℝ) ^ 2 ≤ (U.card : ℝ) *
      (2 * (U.card : ℝ) ^ 2 + 4 * U.card + 12 * (additiveQuadruples U).card) := by
    exact_mod_cast progCount_sq_le hU
  change (progCount U : ℝ) ≤ progBound m
  apply le_of_sq_le_sq _ (by unfold progBound; positivity)
  calc
    _ ≤ (width * m) * (39 * width ^ 2 * (m ^ 2 * L)) :=
      hP.trans (mul_le_mul hn henergy (by positivity) (mul_nonneg hA hm0))
    _ = (39 * width ^ 3) * (m ^ 3 * L) := by ring
    _ ≤ ((2 : ℝ) ^ 16) ^ 2 * (m ^ 3 * L) :=
      mul_le_mul_of_nonneg_right (by norm_num [width]) (by positivity)
    _ = (progBound m) ^ 2 := by
      unfold progBound
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hm0, ← Real.rpow_mul_natCast hL0]
      norm_num [L, mul_assoc]

end

end ErdosSwarm.Erdos530Gap96
