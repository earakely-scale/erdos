import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Sidon extraction for Erdős Problem 530

A map preserving equal pair sums lets us lift a translated modular Sidon set.
Collisions bound the number of points lost when passing to the set of occupied labels.
-/

namespace ErdosSwarm.Erdos530

open Finset
open scoped BigOperators

/-- Unordered pairs of distinct points with the same label, written in increasing order. -/
def labelCollisions {m : ℕ} (B : Finset ℤ) (label : ℤ → ZMod m) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter fun p => p.1 < p.2 ∧ label p.1 = label p.2

/-- Each point lost on passing to the image can be charged to a distinct collision. -/
theorem card_le_card_image_add_collisions {m : ℕ} (B : Finset ℤ) (label : ℤ → ZMod m) :
    B.card ≤ (B.image label).card + (labelCollisions B label).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [labelCollisions]
  | @insert a B ha ih =>
    have hsubset : labelCollisions B label ⊆ labelCollisions (insert a B) label := by
      intro p hp
      simp only [labelCollisions, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨mem_insert_of_mem hp.1.1, mem_insert_of_mem hp.1.2⟩, hp.2⟩
    rw [card_insert_of_notMem ha, image_insert]
    by_cases hlabel : label a ∈ B.image label
    · obtain ⟨b, hb, hba⟩ := mem_image.mp hlabel
      have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
      have gain : ∃ p, p ∈ labelCollisions (insert a B) label ∧
          p ∉ labelCollisions B label := by
        rcases lt_or_gt_of_ne hab with hab | hba'
        · exact ⟨(a, b), by simp [labelCollisions, hb, hab, hba.symm],
            by simp [labelCollisions, ha]⟩
        · exact ⟨(b, a), by simp [labelCollisions, hb, hba', hba],
            by simp [labelCollisions, ha]⟩
      obtain ⟨p, hp, hp'⟩ := gain
      have hcard := card_le_card (insert_subset hp hsubset)
      rw [card_insert_of_notMem hp'] at hcard
      rw [insert_eq_of_mem hlabel]
      omega
    · rw [card_insert_of_notMem hlabel]
      have hcard := card_le_card hsubset
      omega

private theorem exists_translate_intersection {m : ℕ} [NeZero m] (C S : Finset (ZMod m)) :
    ∃ t : ZMod m, C.card * S.card ≤ m * (C.filter fun y => y - t ∈ S).card := by
  classical
  let overlap (t : ZMod m) := (C.filter fun y => y - t ∈ S).card
  have shifts (y : ZMod m) : (univ.filter fun t : ZMod m => y - t ∈ S).card = S.card := by
    have hmap : S.map (Equiv.subLeft y).toEmbedding = univ.filter fun t => y - t ∈ S := by
      ext t
      simp [Equiv.subLeft, sub_eq_neg_add]
    rw [← hmap, card_map]
  have total : ∑ t : ZMod m, overlap t = C.card * S.card := by
    calc
      ∑ t : ZMod m, overlap t
          = ∑ t : ZMod m, ∑ y ∈ C, if y - t ∈ S then 1 else 0 := by
            simp [overlap, Finset.sum_boole]
      _ = ∑ y ∈ C, ∑ t : ZMod m, if y - t ∈ S then 1 else 0 := Finset.sum_comm
      _ = C.card * S.card := by simp [Finset.sum_boole, shifts]
  obtain ⟨t, _, ht⟩ := exists_max_image univ overlap univ_nonempty
  refine ⟨t, ?_⟩
  rw [← total]
  simpa [ZMod.card, nsmul_eq_mul, overlap] using
    (sum_le_card_nsmul univ overlap (overlap t) ht)

/-- A Freiman 2-map on `B` into `ZMod m` lifts a translate of the modular Sidon set `S`
to a Sidon subset of `B` of size at least `(|S| / m) (|B| - D)`, where `D` counts
unordered pairs of distinct elements of `B` with the same label. -/
theorem exists_sidon_subset_of_freiman {m : ℕ} [NeZero m] (B : Finset ℤ)
    (S : Finset (ZMod m)) (label : ℤ → ZMod m) (hS : IsSidon (S : Set (ZMod m)))
    (hlabel : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      a + b = c + d → label a + label b = label c + label d) :
    ∃ T ⊆ B, IsSidon (T : Set ℤ) ∧
      (S.card : ℝ) / m * ((B.card : ℝ) - (labelCollisions B label).card) ≤ T.card := by
  classical
  obtain ⟨t, ht⟩ := exists_translate_intersection (B.image label) S
  let C := (B.image label).filter fun y => y - t ∈ S
  have hsurj : Set.SurjOn label (B : Set ℤ) (C : Set (ZMod m)) := by
    intro y hy
    exact mem_image.mp (mem_filter.mp hy).1
  obtain ⟨T, hTB, hinj, himage⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have hmem (x : ℤ) (hx : x ∈ T) : label x - t ∈ S := by
    have h : label x ∈ C := himage ▸ mem_image_of_mem label hx
    exact (mem_filter.mp h).2
  refine ⟨T, fun _ hx => hTB hx, ?_, ?_⟩
  · intro a ha c hc b hb d hd heq
    have h := hlabel a (hTB ha) b (hTB hb) c (hTB hc) d (hTB hd) heq
    have hshift : (label a - t) + (label b - t) = (label c - t) + (label d - t) := by
      rw [sub_add_sub_comm, sub_add_sub_comm, h]
    have lift_eq {x y : ℤ} (hx : x ∈ T) (hy : y ∈ T)
        (hxy : label x - t = label y - t) : x = y :=
      hinj hx hy (sub_left_inj.mp hxy)
    rcases hS _ (hmem a ha) _ (hmem c hc) _ (hmem b hb) _ (hmem d hd) hshift with h | h
    · exact Or.inl ⟨lift_eq ha hc h.1, lift_eq hb hd h.2⟩
    · exact Or.inr ⟨lift_eq ha hd h.1, lift_eq hb hc h.2⟩
  · have hcard : C.card = T.card := himage ▸ card_image_of_injOn hinj
    change (B.image label).card * S.card ≤ m * C.card at ht
    rw [hcard] at ht
    have hcast : ((B.image label).card : ℝ) * S.card ≤ (m : ℝ) * T.card := by
      exact_mod_cast ht
    have hB : (B.card : ℝ) ≤ (B.image label).card + (labelCollisions B label).card := by
      exact_mod_cast card_le_card_image_add_collisions B label
    have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    calc
      (S.card : ℝ) * ((B.card : ℝ) - (labelCollisions B label).card)
          ≤ (S.card : ℝ) * (B.image label).card :=
            mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hB) (Nat.cast_nonneg _)
      _ ≤ (T.card : ℝ) * m := by simpa [mul_comm] using hcast

end ErdosSwarm.Erdos530
