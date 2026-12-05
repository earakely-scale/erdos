import ErdosSwarm

/-! # Root-import checks for translate covering and a shared list in ℤ/7ℤ -/

namespace CheckTranslateCovering

open Finset ErdosSwarm.Erdos530SidonTranslate ErdosSwarm.Erdos530TemplateConcentration
  ErdosSwarm.Erdos530TranslateCovering
open scoped BigOperators Pointwise

section General

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

example (B : Finset G) (K : ℕ) :
    (∑ a : Fin K → G, (univ.biUnion fun j => a j +ᵥ B)ᶜ.card) =
      Fintype.card G * (Fintype.card G - B.card) ^ K :=
  sum_card_uncovered B K

example (B : Finset G) (K : ℕ) :
    ∃ a : Fin K → G, 1 - (1 - (B.card : ℝ) / Fintype.card G) ^ K ≤
      ((univ.biUnion fun j => a j +ᵥ B).card : ℝ) / Fintype.card G :=
  exists_translateCover B K

example (K : ℕ) :
    (𝔼 a : Fin K → G, ((translateCover ∅ a)ᶜ.card : ℝ) / Fintype.card G) = 1 := by
  simp [expect_uncoveredFraction]

example (K : ℕ) :
    (𝔼 a : Fin (K + 1) → G, ((translateCover univ a)ᶜ.card : ℝ) / Fintype.card G) = 0 := by
  simp [expect_uncoveredFraction]

-- A full set and an empty list give 0^0 = 1 in the uncovered fraction.
example :
    (𝔼 a : Fin 0 → G, ((translateCover univ a)ᶜ.card : ℝ) / Fintype.card G) = 1 := by
  rw [expect_uncoveredFraction]
  simp

example (C : Finset (Finset G)) (bad : Finset G → Finset G) :
    worstListFraction C bad 0 = 0 := by
  simp [worstListFraction, sharedBadShifts]

end General

private abbrev F := ZMod 7

private def image7 : Finset F := {0, 1, 3}
private def singletons : Finset (Finset F) := univ.image fun x : F => {x}
private def pair : Fin 2 → Finset F := ![{0}, {1}]

private def hitShifts (T : Finset F) : Finset F :=
  univ.filter fun z => 0 < translateHits image7 T z

private noncomputable def deviationShifts (T : Finset F) : Finset F :=
  univ.filter fun z => (1 / 2 : ℝ) ≤ |(translateHits image7 T z : ℝ) - 3 / 7|

-- Convert the stated real deviation test to an integer test for kernel enumeration.
private theorem deviation_iff (h : ℕ) : (1 / 2 : ℝ) ≤ |(h : ℝ) - 3 / 7| ↔ 0 < h := by
  cases h with
  | zero => norm_num
  | succ n =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [Nat.cast_succ, abs_of_nonneg (by linarith)]
    exact iff_of_true (by linarith) (Nat.succ_pos _)

private theorem deviationShifts_eq : deviationShifts = hitShifts := by
  funext T
  ext z
  simp only [deviationShifts, hitShifts, mem_filter, mem_univ, true_and, deviation_iff]

private theorem singletons_closed (T : Finset F) (hT : T ∈ singletons) (g : F) :
    g +ᵥ T ∈ singletons := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hT
  exact mem_image.mpr ⟨g + x, mem_univ _, by simp⟩

private theorem single_probability : worstSingleFraction singletons deviationShifts = 3 / 7 := by
  have h : singletons.sup (fun T => (hitShifts T).card) = 3 := by decide +kernel
  norm_num [deviationShifts_eq, worstSingleFraction, h, ZMod.card]

-- Every distinct pair covers five shifts, and a repeated entry covers three.
example : ∀ x y : F, (sharedBadShifts hitShifts ![{x}, {y}]).card =
    if x = y then 3 else 5 := by decide +kernel

-- These are the actual bad shifts for the ordered pair ({0}, {1}).
example : sharedBadShifts deviationShifts pair = {0, 1, 2, 3, 6} := by
  rw [deviationShifts_eq]
  decide +kernel

example : eventFraction (fun z : F => ∃ j : Fin 2,
    (1 / 2 : ℝ) ≤ |(translateHits image7 (pair j) z : ℝ) - 3 / 7|) = 5 / 7 := by
  simp_rw [deviation_iff]
  rw [eventFraction_eq_card]
  have h : (univ.filter fun z : F => ∃ j : Fin 2, 0 < translateHits image7 (pair j) z).card =
      5 := by decide +kernel
  rw [h, ZMod.card]
  norm_num

-- Maximize over all 49 ordered pairs of singleton templates.
example : worstListFraction singletons deviationShifts 2 = 5 / 7 := by
  have h : (Fintype.piFinset (fun _ : Fin 2 => singletons)).sup
      (fun T => (sharedBadShifts hitShifts T).card) = 5 := by decide +kernel
  norm_num [deviationShifts_eq, worstListFraction, h, ZMod.card]

-- Derive the two bounds by applying the hit-count specialization to this test.
example : 33 / 49 ≤ worstListFraction singletons deviationShifts 2 ∧
    worstListFraction singletons deviationShifts 2 ≤ 6 / 7 := by
  have h := translateHits_list_bounds image7 singletons (by decide +kernel) singletons_closed
    (fun h => (1 / 2 : ℝ) ≤ |(h : ℝ) - 3 / 7|) 2
  change 1 - (1 - worstSingleFraction singletons deviationShifts) ^ 2 ≤
    worstListFraction singletons deviationShifts 2 ∧ worstListFraction singletons deviationShifts 2 ≤
    min 1 (2 * worstSingleFraction singletons deviationShifts) at h
  norm_num [single_probability] at h
  exact h

-- Count the 112 missed (singleton list, shift) pairs among all 49 · 7 possibilities.
example : (∑ T ∈ Fintype.piFinset (fun _ : Fin 2 => singletons),
    (sharedBadShifts deviationShifts T)ᶜ.card) = 112 := by
  rw [deviationShifts_eq]
  decide +kernel

example : (𝔼 a : Fin 2 → F, ((translateCover image7 a)ᶜ.card : ℝ) / 7) = 16 / 49 := by
  have h := expect_uncoveredFraction image7 2
  norm_num [ZMod.card, show image7.card = 3 by decide +kernel] at h
  exact h

#print axioms ErdosSwarm.Erdos530TranslateCovering.sum_card_uncovered
#print axioms ErdosSwarm.Erdos530TranslateCovering.expect_uncoveredFraction
#print axioms ErdosSwarm.Erdos530TranslateCovering.exists_translateCover
#print axioms ErdosSwarm.Erdos530TranslateCovering.isGreatest_list_eventFraction
#print axioms ErdosSwarm.Erdos530TranslateCovering.worstListFraction_bounds
#print axioms ErdosSwarm.Erdos530TranslateCovering.translateHits_list_bounds

end CheckTranslateCovering
