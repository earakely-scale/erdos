import ErdosSwarm.Erdos955AliquotItineraries
import ErdosSwarm.Erdos955UntouchableThreeFiftieths

/-!
# Upper Buck density under aliquot preimages

A periodic cover of a target reflects to a cover of its aliquot preimage
outside an upper Buck-null exception. Taking the infimum over covers proves
that every fixed iterate contracts upper Buck density. Each iterate range
therefore has upper Buck density one. The untouchable numbers witness strict
contraction and have lower natural density at least `3/50`.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- Natural densities of periodic supersets of `A` with positive period. -/
def periodicCoverDensities (A : Set ℕ) : Set ℝ :=
  {d | ∃ (m : ℕ) (P : Set ℕ), 0 < m ∧ Function.Periodic (· ∈ P) m ∧ A ⊆ P ∧ P.HasDensity d}

/-- The upper Buck density of a set of naturals. -/
noncomputable def upperBuckDensity (A : Set ℕ) : ℝ := sInf (periodicCoverDensities A)

private theorem one_mem_periodicCoverDensities (A : Set ℕ) : 1 ∈ periodicCoverDensities A :=
  ⟨1, Set.univ, Nat.zero_lt_one, fun _ => rfl, Set.subset_univ _, Set.HasDensity.univ⟩

private theorem nonneg_of_mem_periodicCoverDensities {A : Set ℕ} {d : ℝ}
    (hd : d ∈ periodicCoverDensities A) : 0 ≤ d := by
  obtain ⟨_, _, _, _, _, hP⟩ := hd
  exact hP.nonneg

/-- The density of each periodic cover bounds the infimum from above. -/
theorem upperBuckDensity_le_of_mem {A : Set ℕ} {d : ℝ} (hd : d ∈ periodicCoverDensities A) :
    upperBuckDensity A ≤ d :=
  csInf_le ⟨0, fun _ => nonneg_of_mem_periodicCoverDensities⟩ hd

/-- Every strict upper bound on the infimum is achieved as a strict bound on a cover. -/
theorem upperBuckDensity_lt_iff {A : Set ℕ} {c : ℝ} :
    upperBuckDensity A < c ↔ ∃ d ∈ periodicCoverDensities A, d < c :=
  csInf_lt_iff ⟨0, fun _ => nonneg_of_mem_periodicCoverDensities⟩
    ⟨1, one_mem_periodicCoverDensities A⟩

theorem upperBuckDensity_nonneg (A : Set ℕ) : 0 ≤ upperBuckDensity A :=
  le_csInf ⟨1, one_mem_periodicCoverDensities A⟩ fun _ => nonneg_of_mem_periodicCoverDensities

theorem upperBuckDensity_le_one (A : Set ℕ) : upperBuckDensity A ≤ 1 :=
  upperBuckDensity_le_of_mem (one_mem_periodicCoverDensities A)

/-- Upper natural density is bounded by upper Buck density for every set. -/
theorem upperDensity_le_upperBuckDensity (A : Set ℕ) : A.upperDensity ≤ upperBuckDensity A := by
  apply le_csInf ⟨1, one_mem_periodicCoverDensities A⟩
  rintro d ⟨_, P, _, _, hAP, hd⟩
  exact (limsup_le_limsup (.of_forall (partialDensity_mono_nat hAP))
    (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
    (isBoundedUnder_of ⟨1, P.partialDensity_le_one Set.univ⟩)).trans_eq hd.limsup_eq

/-- For a periodic set its natural density equals the infimum over periodic covers. -/
theorem upperBuckDensity_eq_of_periodic {P : Set ℕ} {m : ℕ} {d : ℝ}
    (hm : 0 < m) (hP : Function.Periodic (· ∈ P) m) (hd : P.HasDensity d) :
    upperBuckDensity P = d :=
  le_antisymm (upperBuckDensity_le_of_mem ⟨m, P, hm, hP, Set.Subset.rfl, hd⟩)
    (hd.limsup_eq.symm.le.trans (upperDensity_le_upperBuckDensity P))

@[simp] theorem upperBuckDensity_univ : upperBuckDensity Set.univ = 1 :=
  upperBuckDensity_eq_of_periodic (m := 1) Nat.zero_lt_one (fun _ => rfl) Set.HasDensity.univ

@[simp] theorem upperBuckDensity_empty : upperBuckDensity ∅ = 0 :=
  upperBuckDensity_eq_of_periodic (m := 1) Nat.zero_lt_one (fun _ => rfl) (Set.HasDensity.empty _)

/-- Vanishing of the numerical infimum is the periodic-cover notion of upper Buck density zero. -/
theorem upperBuckDensity_eq_zero_iff {A : Set ℕ} :
    upperBuckDensity A = 0 ↔ HasBuckDensityZero A := by
  constructor
  · intro h ε hε
    obtain ⟨d, ⟨m, P, hm, hP, hAP, hd⟩, hlt⟩ :=
      upperBuckDensity_lt_iff.mp (h ▸ hε : upperBuckDensity A < ε)
    exact ⟨m, P, d, hm, hP, hAP, hd, hlt⟩
  · intro h
    apply le_antisymm _ (upperBuckDensity_nonneg A)
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    obtain ⟨m, P, d, hm, hP, hAP, hd, hlt⟩ := h ε hε
    exact (upperBuckDensity_le_of_mem ⟨m, P, hm, hP, hAP, hd⟩).trans hlt.le

theorem upperBuckDensity_mono {A B : Set ℕ} (hAB : A ⊆ B) :
    upperBuckDensity A ≤ upperBuckDensity B := by
  apply le_csInf ⟨1, one_mem_periodicCoverDensities B⟩
  rintro d ⟨m, P, hm, hP, hBP, hd⟩
  exact upperBuckDensity_le_of_mem ⟨m, P, hm, hP, hAB.trans hBP, hd⟩

/-- Two periodic covers can be united using a common period. -/
theorem upperBuckDensity_union_le (A B : Set ℕ) :
    upperBuckDensity (A ∪ B) ≤ upperBuckDensity A + upperBuckDensity B := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨a, ⟨m, P, hm, hP, hAP, ha⟩, h₁⟩ := upperBuckDensity_lt_iff.mp
    (show upperBuckDensity A < c - upperBuckDensity B by linarith only [hc])
  obtain ⟨b, ⟨k, Q, hk, hQ, hBQ, hb⟩, h₂⟩ := upperBuckDensity_lt_iff.mp
    (show upperBuckDensity B < c - a by linarith only [h₁])
  obtain ⟨d, hper, hd, hsum⟩ := periodic_union_density hm hk hP hQ ha hb
  exact (upperBuckDensity_le_of_mem ⟨m * k, P ∪ Q, Nat.mul_pos hm hk, hper,
    Set.union_subset_union hAP hBQ, hd⟩).trans (by linarith only [hsum, h₂])

/-- Upper Buck density contracts under the preimage of every fixed aliquot iterate. -/
theorem upperBuckDensity_preimage_iterate_s_le (A : Set ℕ) (k : ℕ) :
    upperBuckDensity (s^[k] ⁻¹' A) ≤ upperBuckDensity A := by
  apply le_csInf ⟨1, one_mem_periodicCoverDensities A⟩
  rintro d ⟨m, P, hm, hP, hAP, hd⟩
  let R : Set ℕ := {n | ((-1) ^ k * (n : ZMod m)).val ∈ P}
  let E := {n : ℕ | ∃ j ≤ k, (s^[j] n : ZMod m) ≠ (-1) ^ j * (n : ZMod m)}
  have hcover : s^[k] ⁻¹' A ⊆ R ∪ E := by
    intro n hn
    refine or_iff_not_imp_right.mpr fun he => ?_
    have hr : (s^[k] n : ZMod m) = (-1) ^ k * (n : ZMod m) := by
      by_contra h
      exact he ⟨k, le_rfl, h⟩
    change ((-1) ^ k * (n : ZMod m)).val ∈ P
    rw [← hr, ZMod.val_natCast, hP.map_mod_nat]
    exact hAP hn
  have hR : upperBuckDensity R = d := by
    apply upperBuckDensity_eq_of_periodic hm (fun n => by simp [R])
    rcases Nat.even_or_odd k with hk | hk
    · simpa [R, hk.neg_one_pow, hP.map_mod_nat] using hd
    · simpa only [R, hk.neg_one_pow, neg_one_mul] using hasDensity_reflected_of_periodic hm hP hd
  have hE : upperBuckDensity E = 0 :=
    upperBuckDensity_eq_zero_iff.mpr (hasBuckDensityZero_aliquot_orbit_exceptions hm k)
  calc
    _ ≤ upperBuckDensity (R ∪ E) := upperBuckDensity_mono hcover
    _ ≤ upperBuckDensity R + upperBuckDensity E := upperBuckDensity_union_le R E
    _ = d := by rw [hR, hE, add_zero]

/-- Taking one aliquot preimage can only decrease upper Buck density. -/
theorem upperBuckDensity_preimage_s_le (A : Set ℕ) :
    upperBuckDensity (s ⁻¹' A) ≤ upperBuckDensity A := by
  simpa only [Function.iterate_one] using upperBuckDensity_preimage_iterate_s_le A 1

/-- The range at each finite depth has full upper Buck density. -/
theorem upperBuckDensity_range_iterate_s (k : ℕ) :
    upperBuckDensity (Set.range (s^[k])) = 1 := by
  apply le_antisymm (upperBuckDensity_le_one _)
  simpa only [Set.preimage_range, upperBuckDensity_univ] using
    upperBuckDensity_preimage_iterate_s_le (Set.range (s^[k])) k

/-- The untouchables have upper Buck density at least `3/50`. -/
theorem three_div_50_le_upperBuckDensity_untouchable :
    (3 / 50 : ℝ) ≤ upperBuckDensity {n : ℕ | n.IsUntouchable} := by
  let U : Set ℕ := {n | n.IsUntouchable}
  have h : U.lowerDensity ≤ U.upperDensity := liminf_le_limsup
    (isBoundedUnder_of ⟨1, U.partialDensity_le_one Set.univ⟩)
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  exact three_div_50_le_lowerDensity_untouchable.trans (h.trans (upperDensity_le_upperBuckDensity U))

/-- The first aliquot preimage of the untouchables has upper Buck density zero. -/
theorem upperBuckDensity_preimage_untouchable :
    upperBuckDensity (s ⁻¹' {n : ℕ | n.IsUntouchable}) = 0 := by
  rw [preimage_untouchable_eq_empty, upperBuckDensity_empty]

/-- The positive upper Buck density of untouchables drops strictly under their first preimage. -/
theorem upperBuckDensity_preimage_untouchable_lt :
    upperBuckDensity (s ⁻¹' {n : ℕ | n.IsUntouchable}) <
      upperBuckDensity {n : ℕ | n.IsUntouchable} := by
  rw [upperBuckDensity_preimage_untouchable]
  exact (by norm_num : (0 : ℝ) < 3 / 50).trans_le three_div_50_le_upperBuckDensity_untouchable

end ErdosSwarm.Erdos955
