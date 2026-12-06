import ErdosSwarm.Erdos530SymbolSpace
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Prescribed sums and signed differences of binary-labelled points

Theorem 5 of `experiments/erdos530/lower-middle-energy2/binary-projection/NOTES.md`
bounds the number of ordered pairs with difference in `D` and sum in `U`. Both
quantities determine the same binary label. Cauchy–Schwarz over those labels also
bounds the number of distinct symbols computed on any restriction of a real set.
-/

namespace ErdosSwarm.Erdos530BinaryPairCount

open Finset Erdos530SymbolSpace
open scoped Pointwise

noncomputable section

/-- Ordered pairs from `C` whose signed difference lies in `D` and whose sum lies in `U`. -/
def prescribedPairs (C D U : Finset ℝ) : Finset (ℝ × ℝ) :=
  (C ×ˢ C).filter fun p => p.1 - p.2 ∈ D ∧ p.1 + p.2 ∈ U

/-- Equation (5), squared. The binary labels may lie in a vector space of any dimension. -/
theorem card_prescribedPairs_sq_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (C D U : Finset ℝ) (f : C → V) (hf : PreservesSums C f) (hinj : Function.Injective f) :
    (prescribedPairs C D U).card ^ 2 ≤ C.card * D.card * U.card := by
  classical
  let P := prescribedPairs C D U
  have hmem (p : P) : (p.1.1 ∈ C ∧ p.1.2 ∈ C) ∧ p.1.1 - p.1.2 ∈ D ∧ p.1.1 + p.1.2 ∈ U := by
    simpa only [P, prescribedPairs, mem_filter, mem_product] using p.2
  let a (p : P) : C := ⟨p.1.1, (hmem p).1.1⟩
  let b (p : P) : C := ⟨p.1.2, (hmem p).1.2⟩
  let label (p : P) := f (a p) + f (b p)
  let gap (p : P) := p.1.1 - p.1.2
  let total (p : P) := p.1.1 + p.1.2
  have hneg (v : V) : -v = v := by
    simpa only [neg_smul, one_smul] using
      congrArg (fun c : ZMod 2 => c • v) (show -(1 : ZMod 2) = 1 by decide)
  -- A signed difference determines the label by applying preservation to the crossed sum.
  have hg : label.FactorsThrough gap := by
    intro p q h
    have crossed := hf (a p) (b q) (a q) (b p) (sub_eq_sub_iff_add_eq_add.mp h)
    simpa only [label, sub_eq_add_neg, hneg] using sub_eq_sub_iff_add_eq_add.mpr crossed
  have ht : label.FactorsThrough total := fun p q h => hf (a p) (b p) (a q) (b q) h
  obtain ⟨gapLabel, hgap⟩ := (Function.factorsThrough_iff label).mp hg
  obtain ⟨sumLabel, hsum⟩ := (Function.factorsThrough_iff label).mp ht
  let W := univ.image label
  let pairs (w : V) := univ.filter fun p : P => label p = w
  let gaps (w : V) := D.filter fun x => gapLabel x = w
  let sums (w : V) := U.filter fun x => sumLabel x = w
  have hfirst (w : V) : (pairs w).card ≤ C.card := by
    -- The first point and the label recover the label of the second point.
    have hi : Set.InjOn a (pairs w) := by
      intro p hp q hq he
      have h : f (a p) + f (b p) = f (a q) + f (b q) :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      rw [he] at h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val he)
        (congrArg Subtype.val (hinj (add_left_cancel h))))
    simpa only [card_univ, Fintype.card_coe] using
      card_le_card_of_injOn a (t := univ) (fun _ _ => mem_univ _) hi
  have hvalues (w : V) : (pairs w).card ≤ (gaps w).card * (sums w).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p : P => (gap p, total p))
    · intro p hp
      have hw : label p = w := (mem_filter.mp hp).2
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨(hmem p).2.1, (congrFun hgap p).symm.trans hw⟩,
         mem_filter.mpr ⟨(hmem p).2.2, (congrFun hsum p).symm.trans hw⟩⟩
    · intro p _ q _ he
      have hd : p.1.1 - p.1.2 = q.1.1 - q.1.2 := congrArg Prod.fst he
      have hs : p.1.1 + p.1.2 = q.1.1 + q.1.2 := congrArg Prod.snd he
      exact Subtype.ext (Prod.ext (by linarith only [hd, hs]) (by linarith only [hd, hs]))
  have hpart : P.card = ∑ w ∈ W, (pairs w).card := by
    simpa only [card_univ, Fintype.card_coe] using card_eq_sum_card_image label univ
  have hbudget (T : Finset ℝ) (key : ℝ → V) :
      ∑ w ∈ W, (T.filter fun x => key x = w).card ≤ T.card := by
    exact (sum_card_fiberwise_eq_card_filter T W key).le.trans (card_filter_le _ _)
  calc
    P.card ^ 2 = (∑ w ∈ W, (pairs w).card) ^ 2 := by rw [hpart]
    _ ≤ (∑ w ∈ W, C.card * (gaps w).card) * ∑ w ∈ W, (sums w).card := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul W
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      intro w _
      simpa only [sq, Nat.mul_assoc] using Nat.mul_le_mul (hfirst w) (hvalues w)
    _ ≤ C.card * D.card * U.card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hbudget D gapLabel)) (hbudget U sumLabel)

/-- Distinct binary symbols computed in the restriction `B` are controlled by the
ambient difference and sum sets of `A`. -/
theorem classCount_cube_le_card_sub_mul_card_add {A B : Finset ℝ} (hBA : B ⊆ A) :
    classCount (ZMod 2) B ^ 3 ≤ (A - A).card * (A + A).card := by
  classical
  let g (x : ℝ) : SymbolSpace (ZMod 2) B :=
    if hx : x ∈ B then symbol (ZMod 2) B ⟨x, hx⟩ else 0
  let W := univ.image (symbol (ZMod 2) B)
  have hsurj : Set.SurjOn g B W := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    exact ⟨b, b.2, dif_pos b.2⟩
  obtain ⟨C, hCB, hinj, hW⟩ := exists_subset_injOn_image_eq_of_surjOn (B : Set ℝ) W hsurj
  have hcard : C.card = classCount (ZMod 2) B :=
    (card_image_of_injOn hinj).symm.trans (congrArg card hW)
  let i (c : C) : B := ⟨c.1, hCB c.2⟩
  have hg (c : C) : g c.1 = symbol (ZMod 2) B (i c) := dif_pos (hCB c.2)
  have hf : PreservesSums C (fun c => g c.1) := by
    intro a b c d h
    simpa only [hg] using symbol_preservesSums (ZMod 2) B (i a) (i b) (i c) (i d) h
  have hi : Function.Injective (fun c : C => g c.1) := fun c d h => Subtype.ext (hinj c.2 d.2 h)
  have hCA : C ⊆ A := fun _ hx => hBA (hCB hx)
  have hall : prescribedPairs C (A - A) (A + A) = C ×ˢ C := by
    apply filter_eq_self.mpr
    intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨sub_mem_sub (hCA ha) (hCA hb), add_mem_add (hCA ha) (hCA hb)⟩
  rw [← hcard]
  obtain hC | hC := C.eq_empty_or_nonempty
  · simp [hC]
  · have h := card_prescribedPairs_sq_le C (A - A) (A + A) _ hf hi
    rw [hall, card_product] at h
    apply Nat.le_of_mul_le_mul_left _ hC.card_pos
    calc
      C.card * C.card ^ 3 = (C.card * C.card) ^ 2 := by ring
      _ ≤ C.card * (A - A).card * (A + A).card := h
      _ = C.card * ((A - A).card * (A + A).card) := Nat.mul_assoc ..

end

end ErdosSwarm.Erdos530BinaryPairCount
