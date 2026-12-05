import ErdosSwarm.Erdos530DigitLevel
import Mathlib.Combinatorics.Additive.Energy

/-!
# The energy of the base-16 digit box for Erdős problem 530

The digit box `D_r = Erdos530DigitLevel.digitBox r` consists of the numbers with `r` base-16
digits in `{0, …, 7}`. Its
additive energy (Mathlib's `Finset.addEnergy`, the number of ordered quadruples
`(a₁, a₂, b₁, b₂)` with `a₁ + b₁ = a₂ + b₂`) is exactly `344 ^ r`: no sum of two digits
carries, so an equality of pair sums holds digit by digit, and one digit contributes
`1² + 2² + ⋯ + 8² + ⋯ + 2² + 1² = 344`. Every subset of `D_r` therefore has energy at most
`344 ^ r`. Adjoining a finite set `G` to any finite `B` adds at most `4 |G| |B ∪ G|²` ordered
equalities: choose the slot of a point of `G` and two other entries; the last is determined.

These are the finite energy estimates in §6 of
`experiments/erdos530/lower-middle-energy/NOTES.md`. Nothing here bears on the structural
implication for arbitrary sets in the middle energy range, which remains open.
-/

namespace ErdosSwarm.Erdos530DigitEnergy

open Finset Erdos530DigitLevel

section General

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A map that is injective on `s` and preserves and reflects equality of pair sums on `s`
preserves the additive energy of `s`. -/
theorem addEnergy_image_of_sum_iff [Add α] [Add β] (f : α → β) (s : Finset α)
    (hinj : Set.InjOn f s)
    (hf : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, f a + f b = f c + f d ↔ a + b = c + d) :
    (s.image f).addEnergy (s.image f) = s.addEnergy s := by
  unfold Finset.addEnergy
  symm
  refine card_bij (fun x _ => ((f x.1.1, f x.1.2), (f x.2.1, f x.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
    simp only [mem_filter, mem_product] at hx
    obtain ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, h⟩ := hx
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨mem_image_of_mem f ha₁, mem_image_of_mem f ha₂⟩, mem_image_of_mem f hb₁,
      mem_image_of_mem f hb₂⟩, (hf a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂).2 h⟩
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨c₁, c₂⟩, d₁, d₂⟩ hy h
    simp only [mem_filter, mem_product] at hx hy
    obtain ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, -⟩ := hx
    obtain ⟨⟨⟨hc₁, hc₂⟩, hd₁, hd₂⟩, -⟩ := hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
    rw [hinj ha₁ hc₁ h₁, hinj ha₂ hc₂ h₂, hinj hb₁ hd₁ h₃, hinj hb₂ hd₂ h₄]
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx
    obtain ⟨⟨⟨⟨a₁, ha₁, rfl⟩, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, rfl⟩, b₂, hb₂, rfl⟩, h⟩ := hx
    refine ⟨((a₁, a₂), (b₁, b₂)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, (hf a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂).1 h⟩

/-- The additive energy of a product set is the product of the energies. -/
theorem addEnergy_product [Add α] [Add β] (s : Finset α) (t : Finset β) :
    (s ×ˢ t).addEnergy (s ×ˢ t) = s.addEnergy s * t.addEnergy t := by
  unfold Finset.addEnergy
  rw [← card_product]
  refine card_nbij' (fun x => (((x.1.1.1, x.1.2.1), (x.2.1.1, x.2.2.1)),
      ((x.1.1.2, x.1.2.2), (x.2.1.2, x.2.2.2))))
    (fun y => (((y.1.1.1, y.2.1.1), (y.1.1.2, y.2.1.2)),
      ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨a₁, a₁'⟩, a₂, a₂'⟩, ⟨b₁, b₁'⟩, b₂, b₂'⟩ hx
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.mk.injEq,
      coe_product, Set.mem_prod] at hx ⊢
    tauto
  · rintro ⟨⟨⟨a₁, a₂⟩, b₁, b₂⟩, ⟨a₁', a₂'⟩, b₁', b₂'⟩ hy
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.mk.injEq,
      coe_product, Set.mem_prod] at hy ⊢
    tauto
  · rintro ⟨⟨⟨a₁, a₁'⟩, a₂, a₂'⟩, ⟨b₁, b₁'⟩, b₂, b₂'⟩ -
    rfl
  · rintro ⟨⟨⟨a₁, a₂⟩, b₁, b₂⟩, ⟨a₁', a₂'⟩, b₁', b₂'⟩ -
    rfl

/-- Adjoining `G` to `B` creates at most `4 |G| |B ∪ G|²` new ordered equalities of pair
sums: fix the slot of an element of `G` and two of the other three entries. The sets may
overlap, and summands may repeat. -/
theorem addEnergy_union_le [AddCommMonoid α] [IsCancelAdd α] (B G : Finset α) :
    (B ∪ G).addEnergy (B ∪ G) ≤ B.addEnergy B + 4 * G.card * (B ∪ G).card ^ 2 := by
  set A := B ∪ G with hA
  have key : ∀ g : (α × α) × α × α → α × α × α,
      (∀ x y : (α × α) × α × α, x.1.1 + x.2.1 = x.1.2 + x.2.2 → y.1.1 + y.2.1 = y.1.2 + y.2.2 →
        g x = g y → x = y) →
      ∀ P : Finset ((α × α) × α × α), (∀ x ∈ P, x.1.1 + x.2.1 = x.1.2 + x.2.2) →
        (∀ x ∈ P, g x ∈ G ×ˢ A ×ˢ A) → P.card ≤ G.card * A.card ^ 2 := by
    intro g hg P hP hmem
    calc P.card ≤ (G ×ˢ A ×ˢ A).card :=
          card_le_card_of_injOn g hmem fun x hx y hy h => hg x y (hP x hx) (hP y hy) h
      _ = G.card * A.card ^ 2 := by rw [card_product, card_product, sq]
  set Q := {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2} with hQ
  have hQeq : ∀ P : Finset ((α × α) × α × α), P ⊆ Q → ∀ x ∈ P, x.1.1 + x.2.1 = x.1.2 + x.2.2 :=
    fun P hPQ x hx => (mem_filter.mp (hPQ hx)).2
  have hQmem : ∀ x ∈ Q, x.1.1 ∈ A ∧ x.1.2 ∈ A ∧ x.2.1 ∈ A ∧ x.2.2 ∈ A := by
    intro x hx
    simp only [hQ, mem_filter, mem_product] at hx
    tauto
  have h₁ : (Q.filter fun x => x.1.1 ∈ G).card ≤ G.card * A.card ^ 2 := by
    refine key (fun x => (x.1.1, x.1.2, x.2.1)) ?_ _ (hQeq _ (filter_subset _ _)) ?_
    · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ ⟨⟨c₁, c₂⟩, d₁, d₂⟩ hx hy h
      simp only [Prod.mk.injEq] at h hx hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, rfl, add_left_cancel (hx.symm.trans hy)⟩
    · intro x hx
      have := hQmem x (mem_of_mem_filter x hx)
      simp only [mem_product]
      exact ⟨(mem_filter.mp hx).2, this.2.1, this.2.2.1⟩
  have h₂ : (Q.filter fun x => x.1.2 ∈ G).card ≤ G.card * A.card ^ 2 := by
    refine key (fun x => (x.1.2, x.1.1, x.2.2)) ?_ _ (hQeq _ (filter_subset _ _)) ?_
    · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ ⟨⟨c₁, c₂⟩, d₁, d₂⟩ hx hy h
      simp only [Prod.mk.injEq] at h hx hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, add_left_cancel (hx.trans hy.symm), rfl⟩
    · intro x hx
      have := hQmem x (mem_of_mem_filter x hx)
      simp only [mem_product]
      exact ⟨(mem_filter.mp hx).2, this.1, this.2.2.2⟩
  have h₃ : (Q.filter fun x => x.2.1 ∈ G).card ≤ G.card * A.card ^ 2 := by
    refine key (fun x => (x.2.1, x.1.1, x.2.2)) ?_ _ (hQeq _ (filter_subset _ _)) ?_
    · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ ⟨⟨c₁, c₂⟩, d₁, d₂⟩ hx hy h
      simp only [Prod.mk.injEq] at h hx hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨rfl, add_right_cancel (hx.symm.trans hy)⟩, rfl, rfl⟩
    · intro x hx
      have := hQmem x (mem_of_mem_filter x hx)
      simp only [mem_product]
      exact ⟨(mem_filter.mp hx).2, this.1, this.2.2.2⟩
  have h₄ : (Q.filter fun x => x.2.2 ∈ G).card ≤ G.card * A.card ^ 2 := by
    refine key (fun x => (x.2.2, x.1.2, x.2.1)) ?_ _ (hQeq _ (filter_subset _ _)) ?_
    · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ ⟨⟨c₁, c₂⟩, d₁, d₂⟩ hx hy h
      simp only [Prod.mk.injEq] at h hx hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨add_right_cancel (hx.trans hy.symm), rfl⟩, rfl, rfl⟩
    · intro x hx
      have := hQmem x (mem_of_mem_filter x hx)
      simp only [mem_product]
      exact ⟨(mem_filter.mp hx).2, this.2.1, this.2.2.1⟩
  have hcover : Q ⊆ {x ∈ (B ×ˢ B) ×ˢ B ×ˢ B | x.1.1 + x.2.1 = x.1.2 + x.2.2} ∪
      ((Q.filter fun x => x.1.1 ∈ G) ∪ ((Q.filter fun x => x.1.2 ∈ G) ∪
        ((Q.filter fun x => x.2.1 ∈ G) ∪ (Q.filter fun x => x.2.2 ∈ G)))) := by
    intro x hx
    have hm := hQmem x hx
    have he := (mem_filter.mp hx).2
    simp only [hA, mem_union] at hm
    simp only [mem_union, mem_filter, mem_product]
    tauto
  calc A.addEnergy A = Q.card := rfl
    _ ≤ _ := card_le_card hcover
    _ ≤ B.addEnergy B + ((Q.filter fun x => x.1.1 ∈ G).card + ((Q.filter fun x => x.1.2 ∈ G).card +
          ((Q.filter fun x => x.2.1 ∈ G).card + (Q.filter fun x => x.2.2 ∈ G).card))) := by
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        exact card_union_le _ _
    _ ≤ B.addEnergy B + 4 * G.card * A.card ^ 2 := by
        have : 4 * G.card * A.card ^ 2 = G.card * A.card ^ 2 + (G.card * A.card ^ 2 +
            (G.card * A.card ^ 2 + G.card * A.card ^ 2)) := by ring
        rw [this]
        gcongr

end General

/-- Appending a leading digit: `D_{r+1} = {x + 16 y : x < 8, y ∈ D_r}`. -/
theorem digitBox_succ (r : ℕ) :
    digitBox (r + 1) = (range 8 ×ˢ digitBox r).image fun p => p.1 + 16 * p.2 := by
  ext n
  simp only [digitBox, mem_image, Behrend.mem_box, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a 0, Behrend.map 16 (a ∘ Fin.succ), ⟨ha 0, a ∘ Fin.succ, fun i => ha i.succ, rfl⟩,
      by rw [Behrend.map_succ', mul_comm]⟩
  · rintro ⟨x, y, ⟨hx, b, hb, rfl⟩, rfl⟩
    refine ⟨Fin.cons x b, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hb j
    · rw [Behrend.map_succ', mul_comm]
      rfl

theorem addEnergy_range_eight : (range 8).addEnergy (range 8) = 344 := by
  decide +kernel

/-- The energy of the digit box: `E(D_r) = 344 ^ r`. -/
theorem addEnergy_digitBox (r : ℕ) : (digitBox r).addEnergy (digitBox r) = 344 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [digitBox_succ, addEnergy_image_of_sum_iff, addEnergy_product, addEnergy_range_eight, ih,
      pow_succ, mul_comm]
    · rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hx'
      simp only [Prod.mk.injEq]
      dsimp only at h
      omega
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ ⟨x₃, y₃⟩ h₃ ⟨x₄, y₄⟩ h₄
      simp only [mem_product, mem_range] at h₁ h₂ h₃ h₄
      simp only [Prod.mk_add_mk, Prod.mk.injEq]
      omega

/-- Every set of numbers with `r` base-16 digits in `{0, …, 7}` has energy at most `344 ^ r`. -/
theorem addEnergy_le_of_subset_digitBox {r : ℕ} {B : Finset ℕ} (hB : B ⊆ digitBox r) :
    B.addEnergy B ≤ 344 ^ r :=
  (addEnergy_mono hB hB).trans_eq (addEnergy_digitBox r)

/-- The energy of a subset of the digit box together with an arbitrary finite scaffold. -/
theorem addEnergy_union_le_of_subset_digitBox {r : ℕ} {B : Finset ℕ} (hB : B ⊆ digitBox r)
    (G : Finset ℕ) :
    (B ∪ G).addEnergy (B ∪ G) ≤ 344 ^ r + 4 * G.card * (B ∪ G).card ^ 2 :=
  (addEnergy_union_le B G).trans (Nat.add_le_add_right (addEnergy_le_of_subset_digitBox hB) _)

end ErdosSwarm.Erdos530DigitEnergy
