import ErdosSwarm.Erdos955UpperBuckDensity
import ErdosSwarm.Erdos955UniformIntervals

/-!
# Buck-measurable targets along aliquot orbits

Every fixed aliquot iterate preserves the Buck density of a Buck-measurable
target under preimages. At two times of the same parity, target membership
agrees outside a set of upper Buck density zero. Indeed, periodic covers of
the target and its complement overlap in arbitrarily small density, and the
two iterates have the same residue modulo a common period off a Buck-null set.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)
open scoped symmDiff

/-- A set is Buck-measurable when its upper and lower Buck densities coincide. -/
def BuckMeasurable (A : Set ℕ) : Prop := upperBuckDensity A + upperBuckDensity Aᶜ = 1

theorem one_le_upperBuckDensity_add_compl (A : Set ℕ) :
    1 ≤ upperBuckDensity A + upperBuckDensity Aᶜ := by
  simpa only [Set.union_compl_self, upperBuckDensity_univ] using upperBuckDensity_union_le A Aᶜ

theorem BuckMeasurable.compl {A : Set ℕ} (hA : BuckMeasurable A) : BuckMeasurable Aᶜ := by
  simpa only [BuckMeasurable, compl_compl, add_comm] using hA

/-- Contraction for both a target and its complement gives equality for a measurable target. -/
theorem BuckMeasurable.upperBuckDensity_preimage_iterate_s {A : Set ℕ} (hA : BuckMeasurable A)
    (k : ℕ) : upperBuckDensity (s^[k] ⁻¹' A) = upperBuckDensity A := by
  have hsum := one_le_upperBuckDensity_add_compl (s^[k] ⁻¹' A)
  have hc := upperBuckDensity_preimage_iterate_s_le Aᶜ k
  rw [Set.preimage_compl] at hc
  change upperBuckDensity A + upperBuckDensity Aᶜ = 1 at hA
  exact le_antisymm (upperBuckDensity_preimage_iterate_s_le A k) (by linarith only [hA, hsum, hc])

/-- The preimage under every fixed aliquot iterate is again Buck-measurable. -/
theorem BuckMeasurable.preimage_iterate_s {A : Set ℕ} (hA : BuckMeasurable A) (k : ℕ) :
    BuckMeasurable (s^[k] ⁻¹' A) := by
  unfold BuckMeasurable
  rw [← Set.preimage_compl, hA.upperBuckDensity_preimage_iterate_s,
    hA.compl.upperBuckDensity_preimage_iterate_s]
  exact hA

private theorem hasDensity_inter_of_cover {P Q : Set ℕ} {a b : ℝ} (ha : P.HasDensity a)
    (hb : Q.HasDensity b) (hcover : P ∪ Q = Set.univ) : (P ∩ Q).HasDensity (a + b - 1) := by
  classical
  have hu : (P ∪ Q).HasDensity 1 := by
    rw [hcover]
    exact Set.HasDensity.univ
  refine ((ha.add hb).sub hu).congr fun N => ?_
  rw [sub_eq_iff_eq_add']
  simp only [partialDensity_eq_filter, Set.mem_union, Set.mem_inter_iff, Finset.filter_or,
    Finset.filter_and, ← add_div, ← Nat.cast_add, Finset.card_union_add_card_inter]

/-- Every set of positive period is Buck-measurable. -/
theorem buckMeasurable_of_periodic {P : Set ℕ} {m : ℕ} (hm : 0 < m)
    (hP : Function.Periodic (· ∈ P) m) : BuckMeasurable P := by
  classical
  have hQ : Function.Periodic (· ∈ Pᶜ) m := fun n => congrArg Not (hP n)
  have ha := ErdosSwarm.Erdos929.hasDensity_of_periodic hm hP
  have hb := ErdosSwarm.Erdos929.hasDensity_of_periodic hm hQ
  have h := hasDensity_inter_of_cover (P := P) (Q := Pᶜ) ha hb (Set.union_compl_self P)
  rw [Set.inter_compl_self] at h
  have hz := tendsto_nhds_unique h (Set.HasDensity.empty _)
  unfold BuckMeasurable
  rw [upperBuckDensity_eq_of_periodic hm hP ha, upperBuckDensity_eq_of_periodic hm hQ hb]
  linarith only [hz]

private theorem hasBuckDensityZero_mod_disagreement {m i j : ℕ} (hm : 0 < m)
    (hij : i % 2 = j % 2) :
    HasBuckDensityZero {n : ℕ | s^[i] n % m ≠ s^[j] n % m} := by
  apply (hasBuckDensityZero_aliquot_orbit_exceptions hm (max i j)).mono
  intro n hn
  by_contra he
  have htime (k : ℕ) (hk : k ≤ max i j) : (s^[k] n : ZMod m) = (-1) ^ k * (n : ZMod m) :=
    by_contra fun h => he ⟨k, hk, h⟩
  apply hn
  apply (ZMod.natCast_eq_natCast_iff' ..).mp
  rw [htime i (le_max_left ..), htime j (le_max_right ..), neg_one_pow_eq_pow_mod_two i,
    neg_one_pow_eq_pow_mod_two j, hij]

/-- For two periodic covers of a target and its complement, disagreement at
equal-parity times costs at most the density of the overlap. -/
private theorem upperBuckDensity_symmDiff_le_overlap {A P Q : Set ℕ} {m i j : ℕ}
    (hm : 0 < m) (hP : Function.Periodic (· ∈ P) m) (hQ : Function.Periodic (· ∈ Q) m)
    (hAP : A ⊆ P) (hAQ : Aᶜ ⊆ Q) (hij : i % 2 = j % 2) :
    upperBuckDensity ((s^[i] ⁻¹' A) ∆ (s^[j] ⁻¹' A)) ≤ upperBuckDensity (P ∩ Q) := by
  let E := {n : ℕ | s^[i] n % m ≠ s^[j] n % m}
  have hE : upperBuckDensity E = 0 :=
    upperBuckDensity_eq_zero_iff.mpr (hasBuckDensityZero_mod_disagreement hm hij)
  have hsub : (s^[i] ⁻¹' A) ∆ (s^[j] ⁻¹' A) ⊆ (s^[i] ⁻¹' (P ∩ Q)) ∪ E := by
    intro n hn
    refine or_iff_not_imp_right.mpr fun he => ?_
    have hr : s^[i] n % m = s^[j] n % m := not_not.mp he
    have same {T : Set ℕ} (hT : Function.Periodic (· ∈ T) m) : s^[i] n ∈ T ↔ s^[j] n ∈ T := by
      rw [← hT.map_mod_nat (s^[i] n), ← hT.map_mod_nat (s^[j] n), hr]
    rcases Set.mem_symmDiff.mp hn with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact ⟨hAP hi, (same hQ).mpr (hAQ hj)⟩
    · exact ⟨(same hP).mpr (hAP hj), hAQ hi⟩
  calc
    _ ≤ _ := upperBuckDensity_mono hsub
    _ ≤ upperBuckDensity (s^[i] ⁻¹' (P ∩ Q)) + upperBuckDensity E := upperBuckDensity_union_le _ _
    _ ≤ _ := by
      rw [hE, add_zero]
      exact upperBuckDensity_preimage_iterate_s_le _ _

/-- Iterates whose times have the same parity agree on every Buck-measurable
target outside a set of upper Buck density zero. -/
theorem BuckMeasurable.hasBuckDensityZero_symmDiff_preimage_iterate_s {A : Set ℕ}
    (hA : BuckMeasurable A) {i j : ℕ} (hij : i % 2 = j % 2) :
    HasBuckDensityZero ((s^[i] ⁻¹' A) ∆ (s^[j] ⁻¹' A)) := by
  apply upperBuckDensity_eq_zero_iff.mp
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (upperBuckDensity_nonneg _)
  obtain ⟨a, ⟨m, P, hm, hP, hAP, ha⟩, haε⟩ := upperBuckDensity_lt_iff.mp
    (lt_add_of_pos_right (upperBuckDensity A) (half_pos hε))
  obtain ⟨b, ⟨k, Q, hk, hQ, hAQ, hb⟩, hbε⟩ := upperBuckDensity_lt_iff.mp
    (lt_add_of_pos_right (upperBuckDensity Aᶜ) (half_pos hε))
  have hP' : Function.Periodic (· ∈ P) (m * k) := mul_comm k m ▸ hP.nat_mul k
  have hQ' : Function.Periodic (· ∈ Q) (m * k) := hQ.nat_mul m
  have hcover : P ∪ Q = Set.univ := Set.eq_univ_of_forall fun n =>
    (em (n ∈ A)).elim (fun h => Or.inl (hAP h)) (fun h => Or.inr (hAQ h))
  have hoverlap : upperBuckDensity (P ∩ Q) = a + b - 1 :=
    upperBuckDensity_eq_of_periodic (Nat.mul_pos hm hk) (fun n => congrArg₂ And (hP' n) (hQ' n))
      (hasDensity_inter_of_cover ha hb hcover)
  apply (upperBuckDensity_symmDiff_le_overlap (Nat.mul_pos hm hk) hP' hQ' hAP hAQ hij).trans
  rw [hoverlap]
  change upperBuckDensity A + upperBuckDensity Aᶜ = 1 at hA
  linarith only [hA, haε, hbε]

open scoped Classical in
/-- For every sufficiently large length, the number of disagreements is less
than `ε * L` on every translated interval `[u, u + L)`. -/
theorem BuckMeasurable.uniform_symmDiff_preimage_iterate_s {A : Set ℕ} (hA : BuckMeasurable A)
    {i j : ℕ} (hij : i % 2 = j % 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u : ℕ,
      (intervalCount ((s^[i] ⁻¹' A) ∆ (s^[j] ⁻¹' A)) u L : ℝ) < ε * L :=
  (hA.hasBuckDensityZero_symmDiff_preimage_iterate_s hij).uniform_intervalCount hε

end ErdosSwarm.Erdos955
