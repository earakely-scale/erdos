import ErdosSwarm

/-! Root-import checks for Buck-measurable targets and the parity of aliquot iterates. -/

namespace CheckBuckMeasurable

open ErdosSwarm.Erdos955 Filter
open _root_.Erdos955 (s)
open scoped Classical symmDiff

example {A : Set ℕ} (h : upperBuckDensity A + upperBuckDensity Aᶜ = 1) (k : ℕ) :
    upperBuckDensity (s^[k] ⁻¹' A) = upperBuckDensity A ∧
      upperBuckDensity (s^[k] ⁻¹' A) + upperBuckDensity (s^[k] ⁻¹' A)ᶜ = 1 :=
  ⟨BuckMeasurable.upperBuckDensity_preimage_iterate_s h k, BuckMeasurable.preimage_iterate_s h k⟩

example {A : Set ℕ} (h : upperBuckDensity A + upperBuckDensity Aᶜ = 1) {i j : ℕ}
    (hij : i % 2 = j % 2) :
    HasBuckDensityZero ((s^[i] ⁻¹' A) ∆ (s^[j] ⁻¹' A)) :=
  BuckMeasurable.hasBuckDensityZero_symmDiff_preimage_iterate_s h hij

private def twoModFive : Set ℕ := {n | (n : ZMod 5) = 2}

private theorem measurable_twoModFive : BuckMeasurable twoModFive := by
  apply buckMeasurable_of_periodic (m := 5) (by decide)
  intro n
  change (((n + 5 : ℕ) : ZMod 5) = 2) = ((n : ZMod 5) = 2)
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

example : HasBuckDensityZero ((s^[0] ⁻¹' twoModFive) ∆ (s^[2] ⁻¹' twoModFive)) :=
  measurable_twoModFive.hasBuckDensityZero_symmDiff_preimage_iterate_s (by decide)

example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∀ u : ℕ,
    (intervalCount ((s^[0] ⁻¹' twoModFive) ∆ (s^[2] ⁻¹' twoModFive)) u L : ℝ) < ε * L :=
  measurable_twoModFive.uniform_symmDiff_preimage_iterate_s (by decide) hε

-- At times 0 and 1 the target selects initial residues 2 and 3, respectively.
private theorem opposite_parity_density :
    ((s^[0] ⁻¹' twoModFive) ∆ (s^[1] ⁻¹' twoModFive)).HasDensity (2 / 5) := by
  let F : Set (Fin 2 → ZMod 5) :=
    {f | (f 0 = 2 ∧ f 1 ≠ 2) ∨ (f 1 = 2 ∧ f 0 ≠ 2)}
  have hstart : {a : ZMod 5 | (fun j : Fin 2 => (-1) ^ j.val * a) ∈ F} = {2, 3} := by
    ext a
    simp only [F, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +revert
  have h := hasDensity_aliquot_itineraries (by decide : 0 < 5) 1 F
  rw [hstart, Set.ncard_pair (by decide), Nat.cast_ofNat, Nat.cast_ofNat] at h
  exact h

example : ¬ HasBuckDensityZero ((s^[0] ⁻¹' twoModFive) ∆ (s^[1] ⁻¹' twoModFive)) := by
  intro h
  have heq := tendsto_nhds_unique opposite_parity_density h.hasDensity_zero
  norm_num at heq

#print axioms BuckMeasurable.upperBuckDensity_preimage_iterate_s
#print axioms BuckMeasurable.preimage_iterate_s
#print axioms BuckMeasurable.hasBuckDensityZero_symmDiff_preimage_iterate_s
#print axioms BuckMeasurable.uniform_symmDiff_preimage_iterate_s
#print axioms opposite_parity_density

end CheckBuckMeasurable
