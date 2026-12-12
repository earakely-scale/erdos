import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap93.LargeEvent

/-!
# T4: retained final leaves and deletion probability (Erdős #530, 0.9295 row)

Gap93's `LargeEvent.lean` with the constants of the four-fifths row (`Data.lean`): the
target `⌈κ m⌉` with `κ = q + γ`, the final level `2^44` and its record fraction. A leaf is
retained when its record and its live independence number can together hold the target. The
coarse record bound at zero puts at least `(17/20) m` live vertices in such a leaf, and the
record bound at `17/20` then gives the final record fraction (`retained_leaf_bounds`).
Replay identifies a retained leaf from its record, which bounds the count by
`exp (finalCost M)` (`retained_leaf_count`). The union bound over the outer cover and the
retained leaves, with the leaf tail, gives `large_event_le_exp`.

Gap93's `live_subset_of_mem_leavesT` and the final rules do not depend on the row constants,
so they are used unchanged. T1 (`count_rate`) is a brief of its own, so the last step
`large_event_of_count_rate` takes its inequality as a hypothesis; `Plan.lean` derives the
T4 brief `large_event` from it and `count_rate`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap78 (card_le_indepNum_induce exists_indep_card_eq)
open ErdosSwarm.Erdos530Gap93 (Thresholds leavesT followT FinalRules sampleCost recordFrac capA
  survivors live_subset_of_mem_leavesT)
open scoped Classical

noncomputable section

/-- Final leaves whose record and largest independent set reach the deletion target. -/
def retainedLeaves (M : ℕ) (C : Finset ℕ) : Finset Leaf :=
  (leavesT C (Thresholds.final lastLevel)).filter fun P =>
    target M ≤ P.fixed.card + (P.graph.induce (P.live : Set ℕ)).indepNum

theorem kappa_mul_le_target (M : ℕ) : kappa * m M ≤ (target M : ℝ) := by
  simpa only [target, seedSize, sub_sub_cancel] using Nat.le_ceil (kappa * m M)

/-- The coarse record estimate forces a large live set, where the sharp record bound applies. -/
theorem retained_leaf_bounds (hr : FinalRules) {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ capA * m M) {P : Leaf} (hP : P ∈ retainedLeaves M C) :
    P.fixed ⊆ C ∧ (17 / 20 : ℝ) * m M ≤ P.live.card ∧
      (P.fixed.card : ℝ) ≤ finalFrac * m M := by
  obtain ⟨hP, hkeep⟩ := mem_filter.mp hP
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hP
  obtain ⟨hI, hsid⟩ := mem_filter.mp hI
  have hIC := mem_powerset.mp hI
  let P := (followT C (Thresholds.final lastLevel) I).1.leaf
  change target M ≤ P.fixed.card + (P.graph.induce (P.live : Set ℕ)).indepNum at hkeep
  have hm0 : 0 < m M := lt_of_lt_of_le (by norm_num) hm
  have hL : 1024 ≤ lastLevel := by norm_num [lastLevel]
  have hcoarse : (P.fixed.card : ℝ) ≤ recordFrac capA 0 lastLevel * m M :=
    hr.record hL hm0 hC le_rfl hIC hsid (by simp)
  obtain ⟨J, hJ, _, hcard⟩ := exists_indep_card_eq P.graph P.live
  rw [← hcard] at hkeep
  have htotal : (target M : ℝ) ≤ P.fixed.card + P.live.card := by
    exact_mod_cast hkeep.trans (Nat.add_le_add_left (card_le_card hJ) _)
  have hcoef : (17 / 20 : ℝ) ≤ kappa - recordFrac capA 0 lastLevel := by
    norm_num [kappa, q, gamma, delta, recordFrac, capA, lastLevel]
  have hlive : (17 / 20 : ℝ) * m M ≤ P.live.card := by
    linarith only [mul_le_mul_of_nonneg_right hcoef hm0.le, hcoarse, htotal, kappa_mul_le_target M]
  exact ⟨(hr.path (L := lastLevel) hIC hsid).1.trans hIC, hlive,
    hr.record hL hm0 hC (by norm_num : (0 : ℝ) ≤ 17 / 20) hIC hsid hlive⟩

/-- The retained leaves in a container of size at most `capA · m` have log count at most
`finalCost M`. Replay identifies each leaf from its recorded subset of the container. -/
theorem retained_leaf_count (hr : FinalRules) {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ capA * m M) :
    ((retainedLeaves M C).card : ℝ) ≤ Real.exp (finalCost M) := by
  let r := finalFrac / capA
  let R := retainedLeaves M C
  have hr0 : 0 < r := by norm_num [r, finalFrac, recordFrac, capA, lastLevel]
  have hr1 : r ≤ 1 := by norm_num [r, finalFrac, recordFrac, capA, lastLevel]
  have hinj : Set.InjOn Leaf.fixed (R : Set Leaf) := fun _ hP _ hQ heq =>
    hr.replay (mem_filter.mp hP).1 (mem_filter.mp hQ).1 heq
  have hsub : R.image Leaf.fixed ⊆ C.powerset := by
    intro F hF
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hF
    exact mem_powerset.mpr (retained_leaf_bounds hr hm hC hP).1
  have hCr : (C.card : ℝ) * r ≤ finalFrac * m M := calc
    _ ≤ (capA * m M) * r := mul_le_mul_of_nonneg_right hC hr0.le
    _ = _ := by dsimp [r]; field_simp [capA]
  have hlog : Real.log (capA / finalFrac) = - Real.log r := by
    rw [← Real.log_inv, inv_div]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr0 (finalFrac * m M))
  calc
    _ = ∑ _P ∈ R, r ^ (finalFrac * m M) := by simp [R]
    _ ≤ ∑ P ∈ R, r ^ P.fixed.card := by
      refine sum_le_sum fun P hP => ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (retained_leaf_bounds hr hm hC hP).2.2
    _ = ∑ F ∈ R.image Leaf.fixed, r ^ F.card :=
      (sum_image (f := fun F : Finset ℕ => r ^ F.card) hinj).symm
    _ ≤ ∑ F ∈ C.powerset, r ^ F.card :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0.le _
    _ = (1 + r) ^ C.card := by
      simpa using (prod_one_add (f := fun _ : ℕ => r) C).symm
    _ ≤ Real.exp ((C.card : ℝ) * r) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp r) _
    _ ≤ Real.exp (finalFrac * m M) := Real.exp_le_exp.mpr hCr
    _ = Real.exp (finalCost M) * r ^ (finalFrac * m M) := by
      rw [Real.rpow_def_of_pos hr0, ← Real.exp_add, finalCost, hlog]
      congr 1
      ring

/-- The union bound for a surviving target, retaining the full count and tail exponent. -/
theorem large_event_le_exp (ho : OuterCover) (hr : FinalRules) (hw : FiniteWidth)
    (ht : LeafTail) {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} ≤
      Real.exp (sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) +
        finalCost M - rate * m M) := by
  obtain ⟨𝒞, hcountC, hsizeC, hcoverC⟩ := ho hm
  let μ := deletionLaw (host M) delta
  let bad (P : Leaf) : Set (Mask (host M)) :=
    {ω | (kappa - finalFrac) * m M ≤
      ((P.graph.induce ((P.live \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  have hcov : {ω | containsSidon (survivors M ω) (target M)} ⊆
      ⋃ C ∈ 𝒞, ⋃ P ∈ retainedLeaves M C, bad P := by
    rintro ω ⟨I, hI, hs, hcard⟩
    obtain ⟨C, hC, hIC⟩ := hcoverC I (hI.trans sdiff_subset) hs hcard.ge
    let P := (followT C (Thresholds.final lastLevel) I).1.leaf
    have hP : P ∈ leavesT C (Thresholds.final lastLevel) :=
      mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩
    obtain ⟨hfix, hpath, hind⟩ := hr.path (L := lastLevel) hIC hs
    let J := I \ P.fixed
    have hJ : J ⊆ P.live := by
      intro x hx
      obtain ⟨hxI, hxf⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hpath hxI)).resolve_left hxf
    have hJu : J ⊆ P.live \ deleted (host M) ω := fun x hx =>
      mem_sdiff.mpr ⟨hJ hx, (mem_sdiff.mp (hI (mem_sdiff.mp hx).1)).2⟩
    have hsum : P.fixed.card + J.card = target M := by
      rw [add_comm, card_sdiff_add_card_eq_card hfix, hcard]
    have hret : P ∈ retainedLeaves M C := by
      refine mem_filter.mpr ⟨hP, ?_⟩
      rw [← hsum]
      exact Nat.add_le_add_left (card_le_indepNum_induce hJ hind) _
    have hsurv : (target M : ℝ) ≤ P.fixed.card +
        ((P.graph.induce ((P.live \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ) := by
      exact_mod_cast hsum ▸ Nat.add_le_add_left (card_le_indepNum_induce hJu hind) P.fixed.card
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, P, hret, ?_⟩
    change (kappa - finalFrac) * m M ≤ _
    linarith only [kappa_mul_le_target M, hsurv,
      (retained_leaf_bounds hr hm (hsizeC C hC).2 hret).2.2]
  have htail (C : Finset ℕ) (hC : C ∈ 𝒞) (P : Leaf) (hP : P ∈ retainedLeaves M C) :
      μ.real (bad P) ≤ Real.exp (-rate * m M) := by
    obtain ⟨hmem, hkeep⟩ := mem_filter.mp hP
    have hkeep' : (target M : ℝ) ≤ P.fixed.card +
        ((P.graph.induce (P.live : Set ℕ)).indepNum : ℝ) := by
      exact_mod_cast hkeep
    have hwidth := hw hm (hsizeC C hC).1 (hsizeC C hC).2 P hmem hkeep'
    exact ht hm ((live_subset_of_mem_leavesT hmem).trans (hsizeC C hC).1) P.graph hwidth.le
  let outer := sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18))
  have hper (C : Finset ℕ) (hC : C ∈ 𝒞) :
      μ.real (⋃ P ∈ retainedLeaves M C, bad P) ≤
        Real.exp (finalCost M) * Real.exp (-rate * m M) := calc
    _ ≤ ∑ P ∈ retainedLeaves M C, μ.real (bad P) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _P ∈ retainedLeaves M C, Real.exp (-rate * m M) := sum_le_sum (htail C hC)
    _ = ((retainedLeaves M C).card : ℝ) * Real.exp (-rate * m M) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (retained_leaf_count hr hm (hsizeC C hC).2)
      (Real.exp_pos _).le
  calc
    _ ≤ μ.real (⋃ C ∈ 𝒞, ⋃ P ∈ retainedLeaves M C, bad P) :=
      measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ C ∈ 𝒞, μ.real (⋃ P ∈ retainedLeaves M C, bad P) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _C ∈ 𝒞, Real.exp (finalCost M) * Real.exp (-rate * m M) := sum_le_sum hper
    _ = (𝒞.card : ℝ) * (Real.exp (finalCost M) * Real.exp (-rate * m M)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp outer * (Real.exp (finalCost M) * Real.exp (-rate * m M)) :=
      mul_le_mul_of_nonneg_right hcountC (by positivity)
    _ = Real.exp (outer + finalCost M - rate * m M) := by
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_mul, sub_eq_add_neg]

/-- T4 from T1. The surviving-target probability is below the exact-size comparison
threshold, given the rate inequality of the `count_rate` brief (T1, with the statement of
`Plan.lean`). -/
theorem large_event_of_count_rate (ho : OuterCover) (hr : FinalRules) (hw : FiniteWidth)
    (ht : LeafTail)
    (hc : ∀ {M : ℕ}, LargeHost M →
      sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) + finalCost M +
        Real.log ((M : ℝ) + 1) < rate * m M)
    {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  refine (large_event_le_exp ho hr hw ht hm).trans_lt ?_
  rw [one_div, ← Real.exp_log (by positivity : 0 < (M : ℝ) + 1), ← Real.exp_neg, Real.exp_lt_exp]
  linarith only [hc hm]

end

end ErdosSwarm.Erdos530Gap9295
