import ErdosSwarm.Erdos530TemplateConcentration
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Covering by translates and failure under a shared shift

If the largest single-template failure probability in a translation-closed family
is `u`, the largest failure probability of a length-`K` list under one uniform
shift lies between `1 - (1 - u)^K` and `min 1 (K * u)`. For the lower bound,
count the offset tuples whose translates of a worst template's bad set miss a
fixed point.
-/

namespace ErdosSwarm.Erdos530TranslateCovering

open Finset Erdos530SidonTranslate Erdos530TemplateConcentration
open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Union of the translates of `B` specified by an ordered tuple of offsets. -/
def translateCover (B : Finset G) {K : ℕ} (a : Fin K → G) : Finset G :=
  univ.biUnion fun j => a j +ᵥ B

/-- Total number of missed points, summed over all ordered offset tuples. -/
theorem sum_card_uncovered (B : Finset G) (K : ℕ) :
    (∑ a : Fin K → G, (translateCover B a)ᶜ.card) =
      Fintype.card G * (Fintype.card G - B.card) ^ K := by
  -- At a fixed point z every coordinate avoids precisely the offsets in z + (-B).
  have choices (z : G) : (univ.filter fun a : Fin K → G => z ∉ translateCover B a) =
      Fintype.piFinset (fun _ : Fin K => (z +ᵥ (-B))ᶜ) := by
    ext a
    simp [translateCover, Fintype.mem_piFinset, ← neg_vadd_mem_iff, vadd_eq_add, add_comm]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin K → G))) (t := (univ : Finset G))
    (fun a z => z ∉ translateCover B a)
  have missed (a : Fin K → G) : (univ.filter fun z => z ∉ translateCover B a) =
      (translateCover B a)ᶜ := by ext; simp
  simpa [bipartiteAbove, bipartiteBelow, missed, choices, card_compl] using count

/-- The mean uncovered fraction over uniform offset tuples, including the empty tuple. -/
theorem expect_uncoveredFraction (B : Finset G) (K : ℕ) :
    (𝔼 a : Fin K → G, ((translateCover B a)ᶜ.card : ℝ) / Fintype.card G) =
      (1 - (B.card : ℝ) / Fintype.card G) ^ K := by
  rw [← expect_div, Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, sum_card_uncovered,
    Fintype.card_pi_const, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (card_le_univ B)]
  have hv : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [show 1 - (B.card : ℝ) / Fintype.card G =
    ((Fintype.card G : ℝ) - B.card) / Fintype.card G by field_simp, div_pow]
  field_simp

/-- Some ordered tuple covers at least one minus the mean uncovered fraction. -/
theorem exists_translateCover (B : Finset G) (K : ℕ) :
    ∃ a : Fin K → G, 1 - (1 - (B.card : ℝ) / Fintype.card G) ^ K ≤
      ((translateCover B a).card : ℝ) / Fintype.card G := by
  obtain ⟨a, _, ha⟩ := exists_le_of_expect_le univ_nonempty (expect_uncoveredFraction B K).le
  use a
  rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self (by positivity)] at ha
  linarith

/-- Shifts for which at least one list member fails. The same shift is used at every index. -/
def sharedBadShifts (bad : Finset G → Finset G) {K : ℕ} (T : Fin K → Finset G) : Finset G :=
  univ.biUnion fun j => bad (T j)

omit [AddCommGroup G] in
/-- The shared union counts precisely the event used in the shared-shift concentration bound. -/
theorem eventFraction_shared (bad : Finset G → Finset G) {K : ℕ} (T : Fin K → Finset G) :
    eventFraction (fun z => ∃ j, z ∈ bad (T j)) = ((sharedBadShifts bad T).card : ℝ) /
      Fintype.card G := by
  classical
  rw [eventFraction_eq_card]
  have h : (univ.filter fun z => ∃ j, z ∈ bad (T j)) = sharedBadShifts bad T := by
    ext z
    simp [sharedBadShifts]
  rw [h]

/-- Largest single-template failure probability in the family `C`. -/
noncomputable def worstSingleFraction (C : Finset (Finset G)) (bad : Finset G → Finset G) : ℝ :=
  ↑(C.sup (fun T => (bad T).card)) / (Fintype.card G : ℝ)

/-- Largest failure probability among ordered length-`K` lists in `C`, allowing repeats. -/
noncomputable def worstListFraction (C : Finset (Finset G)) (bad : Finset G → Finset G)
    (K : ℕ) : ℝ :=
  ↑((Fintype.piFinset (fun _ : Fin K => C)).sup (fun T => (sharedBadShifts bad T).card)) /
    (Fintype.card G : ℝ)

omit [AddCommGroup G] in
/-- The maximum is attained and bounds the event probability of every admissible list. -/
theorem isGreatest_list_eventFraction (C : Finset (Finset G)) (hC : C.Nonempty)
    (bad : Finset G → Finset G) (K : ℕ) :
    IsGreatest {q : ℝ | ∃ T : Fin K → Finset G, (∀ j, T j ∈ C) ∧
      eventFraction (fun z => ∃ j, z ∈ bad (T j)) = q} (worstListFraction C bad K) := by
  constructor
  · obtain ⟨T, hT, heq⟩ := exists_mem_eq_sup _ (hC.piFinset_const (ι := Fin K))
      (fun T => (sharedBadShifts bad T).card)
    exact ⟨T, Fintype.mem_piFinset.mp hT, by rw [eventFraction_shared, worstListFraction, heq]⟩
  · rintro _ ⟨T, hT, rfl⟩
    rw [eventFraction_shared, worstListFraction]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.le_sup (f := fun L => (sharedBadShifts bad L).card)
      (Fintype.mem_piFinset.mpr hT)

/-- For a translation-closed family, equivariance of the failure sets bounds the largest
shared-list probability in terms of the largest single-template probability. -/
theorem worstListFraction_bounds (C : Finset (Finset G)) (hC : C.Nonempty)
    (hclosed : ∀ T ∈ C, ∀ g : G, g +ᵥ T ∈ C) (bad : Finset G → Finset G)
    (hbad : ∀ T ∈ C, ∀ g : G, bad (g +ᵥ T) = (-g) +ᵥ bad T) (K : ℕ) :
    let u := worstSingleFraction C bad
    1 - (1 - u) ^ K ≤ worstListFraction C bad K ∧
      worstListFraction C bad K ≤ min 1 (K * u) := by
  let lists := Fintype.piFinset (fun _ : Fin K => C)
  let best := C.sup (fun T => (bad T).card)
  let bestList := lists.sup (fun T => (sharedBadShifts bad T).card)
  have hv : (0 : ℝ) < Fintype.card G := by positivity
  change 1 - (1 - (best : ℝ) / Fintype.card G) ^ K ≤ (bestList : ℝ) / Fintype.card G ∧
    (bestList : ℝ) / Fintype.card G ≤ min 1 (K * ((best : ℝ) / Fintype.card G))
  constructor
  · obtain ⟨T, hT, hbest⟩ := exists_mem_eq_sup C hC (fun T => (bad T).card)
    obtain ⟨a, ha⟩ := exists_translateCover (bad T) K
    -- Negating the offsets on T gives the desired positive offsets on its bad shifts.
    let L (j : Fin K) := (-a j) +ᵥ T
    have hL : L ∈ lists := Fintype.mem_piFinset.mpr fun j => hclosed T hT (-a j)
    have hcover : sharedBadShifts bad L = translateCover (bad T) a := by
      simp [sharedBadShifts, L, hbad T hT, translateCover]
    have hle : (translateCover (bad T) a).card ≤ bestList := hcover ▸
      (Finset.le_sup (f := fun L => (sharedBadShifts bad L).card) hL)
    change best = (bad T).card at hbest
    rw [hbest]
    exact ha.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) hv.le)
  · apply le_min
    · apply (div_le_iff₀ hv).2
      rw [one_mul]
      exact_mod_cast (Finset.sup_le fun L _ => card_le_univ (sharedBadShifts bad L) :
        bestList ≤ Fintype.card G)
    · rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hv.le
      have hle : bestList ≤ K * best := by
        apply Finset.sup_le
        intro L hL
        simpa only [sharedBadShifts, card_univ, Fintype.card_fin] using
          card_biUnion_le_card_mul univ (fun j => bad (L j)) best
            (fun j _ => Finset.le_sup (f := fun T => (bad T).card) (Fintype.mem_piFinset.mp hL j))
      exact_mod_cast hle

/-- Any test of the translated template shifts its failure set by the opposite offset. -/
theorem badShifts_vadd (fails : Finset G → Prop) [DecidablePred fails] (T : Finset G) (g : G) :
    (univ.filter fun z : G => fails (z +ᵥ (g +ᵥ T))) =
      (-g) +ᵥ (univ.filter fun z : G => fails (z +ᵥ T)) := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_neg_vadd_finset_iff, vadd_eq_add,
    ← add_vadd, add_comm z g]

/-- Specialization to any failure predicate on the number of hits of a fixed image. -/
theorem translateHits_list_bounds (I : Finset G) (C : Finset (Finset G)) (hC : C.Nonempty)
    (hclosed : ∀ T ∈ C, ∀ g : G, g +ᵥ T ∈ C) (fails : ℕ → Prop) [DecidablePred fails]
    (K : ℕ) :
    let bad (T : Finset G) := univ.filter fun z : G => fails (translateHits I T z)
    let u := worstSingleFraction C bad
    1 - (1 - u) ^ K ≤ worstListFraction C bad K ∧
      worstListFraction C bad K ≤ min 1 (K * u) :=
  worstListFraction_bounds C hC hclosed _ (fun T _ g =>
    badShifts_vadd (fun U => fails (I ∩ U).card) T g) K

end ErdosSwarm.Erdos530TranslateCovering
