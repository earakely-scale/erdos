import ErdosSwarm.Erdos530Progression
import ErdosSwarm.Erdos530SymbolSpace

/-!
# Binary classes and Roth numbers for Erdős problem 530

Proposition 7 of `experiments/erdos530/lower-middle-energy2/binary-projection/NOTES.md`
chooses a representative of every binary symbol in a restriction. A three-term
progression among these representatives has equal endpoint symbols, since the middle
symbol doubles to zero. If doubling is injective in the source, the progression is constant.
-/

namespace ErdosSwarm.Erdos530BinaryRoth

open Finset Erdos530SymbolSpace

variable {α : Type*} [AddCommMonoid α]

/-- For a sum-preserving binary labelling, every choice of one point per label is
progression-free. -/
theorem threeAPFree_range_of_section (hdbl : Function.Injective fun a : α => a + a)
    {B : Finset α} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : B → V} (hf : PreservesSums B f)
    (rep : Set.range f → B) (hrep : ∀ w, f (rep w) = w) :
    ThreeAPFree (Set.range fun w => (rep w : α)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
  have hlabels := hf (rep x) (rep z) (rep y) (rep y) h
  have hxz : x = z := Subtype.ext (sub_eq_zero.mp (by
    simpa only [hrep, ZModModule.add_self, ZModModule.sub_eq_add] using hlabels))
  subst z
  exact hdbl h

/-- A restriction has a progression-free subset of size exactly its binary class count. -/
theorem exists_threeAPFree_representatives (hdbl : Function.Injective fun a : α => a + a)
    (B : Finset α) :
    ∃ C ⊆ B, C.card = classCount (ZMod 2) B ∧ ThreeAPFree (C : Set α) := by
  classical
  let f := symbol (ZMod 2) B
  let point (w : Set.range f) : α := (Set.rangeSplitting f w : B)
  have hinj : Function.Injective point :=
    Subtype.val_injective.comp (Set.rangeSplitting_injective f)
  refine ⟨univ.image point, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨w, _, rfl⟩ := mem_image.mp ha
    exact (Set.rangeSplitting f w).property
  · rw [card_image_of_injective _ hinj, card_univ, classCount_eq_card_range,
      Nat.card_eq_fintype_card]
  · simpa only [coe_image, coe_univ, Set.image_univ, point] using
      threeAPFree_range_of_section hdbl (symbol_preservesSums (ZMod 2) B)
        (Set.rangeSplitting f) (Set.apply_rangeSplitting f)

/-- Symbols computed on `B` are bounded by the Roth number of any ambient `A ⊇ B`. -/
theorem classCount_le_addRothNumber [DecidableEq α]
    (hdbl : Function.Injective fun a : α => a + a) {A B : Finset α} (hBA : B ⊆ A) :
    classCount (ZMod 2) B ≤ addRothNumber A := by
  obtain ⟨C, hCB, hcard, hfree⟩ := exists_threeAPFree_representatives hdbl B
  rw [← hcard]
  exact hfree.le_addRothNumber (hCB.trans hBA)

/-- A cover by positive-step length-`L` rows costs at most one Roth number per row,
including when the rows intersect. -/
theorem classCount_le_card_mul_rothNumberNat {B : Finset ℕ}
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, 0 < p.2) (L : ℕ)
    (hcover : ∀ n ∈ B, ∃ p ∈ P, ∃ i < L, n = p.1 + p.2 * i) :
    classCount (ZMod 2) B ≤ P.card * rothNumberNat L := by
  obtain ⟨C, hCB, hcard, hfree⟩ := exists_threeAPFree_representatives
    (fun (a b : ℕ) (h : a + a = b + b) => by omega) B
  have hcovered : (C.filter fun n => ∃ p ∈ P, ∃ i < L, n = p.1 + p.2 * i) = C :=
    filter_eq_self.mpr fun n hn => hcover n (hCB hn)
  simpa only [union_empty, card_empty, Nat.add_zero, hcovered, hcard] using
    Erdos530Progression.card_union_inter_progressions_le_rothNumberNat hfree ∅ P hP L

end ErdosSwarm.Erdos530BinaryRoth
