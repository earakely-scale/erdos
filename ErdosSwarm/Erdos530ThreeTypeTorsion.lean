import Mathlib

/-!
# Erdős #530, three-type model: exact shift-2 tilings

This is the three-type model of `experiments/erdos530/upper-block-34/three-type/`. In a finite
abelian group `G`, take finite sets `A X Y`. Condition (T) says that every `g : G` occurs exactly
once among the differences `x - a`, `a - x` (with `a ∈ A`, `x ∈ X`) and `y - a` (with `a ∈ A`,
`y ∈ Y`).

* `tilingCount A X Y g` counts those occurrences of `g`, and `ExactTiling A X Y` says each count
  is `1`.
* `DistinctDiffs Y` says the nonzero differences of `Y` are pairwise distinct (a Sidon-type
  condition).

We prove three facts.

* `card_inter_eq_one_of_exactTiling`: `|A ∩ Y| = 1` (the "value at zero" of `EXACT_CYCLIC.md`).
* `disjoint_of_exactTiling`: `X ∩ Y = ∅`.
* `card_two_torsion_le_of_exactTiling`: if moreover `DistinctDiffs Y`, then `|G[2]| ≤ |A|`
  (Lemma 4 of `DIRECT_FACTOR.md`).

The key point is that for a 2-torsion element `h` (`h + h = 0`) the first two counts agree, so
`tilingCount A X Y h = 2c + d` with `d` the third count. Exactness forces `c = 0` and `d = 1`.
For the torsion bound, the pairs `(a, y) ∈ A × Y` with `y - a` of order dividing 2 cover `G[2]`
through `(a, y) ↦ y - a`. Two such pairs with the same `a` and `y ≠ y'` would give
`y - y' = y' - y`, against `DistinctDiffs Y`; so `(a, y) ↦ a` is injective on them.

The hypotheses are weaker than the note's condition (i): neither balance nor `|G| = 3k²` is used.
-/

open Finset

namespace ErdosSwarm.Erdos530ThreeType

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of times `g` occurs among `x - a`, `a - x` (`a ∈ A`, `x ∈ X`) and `y - a`
(`a ∈ A`, `y ∈ Y`). -/
def tilingCount (A X Y : Finset G) (g : G) : ℕ :=
  ((A ×ˢ X).filter fun p => p.2 - p.1 = g).card +
    ((A ×ˢ X).filter fun p => p.1 - p.2 = g).card +
    ((A ×ˢ Y).filter fun p => p.2 - p.1 = g).card

/-- Condition (T): every group element occurs exactly once. -/
def ExactTiling (A X Y : Finset G) : Prop := ∀ g, tilingCount A X Y g = 1

/-- The nonzero differences of `Y` are pairwise distinct. -/
def DistinctDiffs (Y : Finset G) : Prop :=
  ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ y₃ ∈ Y, ∀ y₄ ∈ Y, y₁ ≠ y₂ → y₁ - y₂ = y₃ - y₄ → y₁ = y₃ ∧ y₂ = y₄

/-- For `h + h = 0` the counts of `x - a = h` and `a - x = h` agree. -/
theorem card_sub_eq_card_sub_swap (A X : Finset G) {h : G} (hh : h + h = 0) :
    ((A ×ˢ X).filter fun p => p.1 - p.2 = h).card =
      ((A ×ˢ X).filter fun p => p.2 - p.1 = h).card := by
  have hneg : -h = h := neg_eq_of_add_eq_zero_right hh
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  constructor
  · intro e
    rw [← neg_sub, e, hneg]
  · intro e
    rw [← neg_sub, e, hneg]

/-- At a 2-torsion element the count is `2c + d`. -/
theorem tilingCount_of_two_torsion (A X Y : Finset G) {h : G} (hh : h + h = 0) :
    tilingCount A X Y h =
      2 * ((A ×ˢ X).filter fun p => p.2 - p.1 = h).card +
        ((A ×ˢ Y).filter fun p => p.2 - p.1 = h).card := by
  unfold tilingCount
  rw [card_sub_eq_card_sub_swap A X hh]
  ring

/-- Exactness at a 2-torsion element: the third count is `1`. -/
theorem card_third_eq_one_of_two_torsion {A X Y : Finset G} (hT : ExactTiling A X Y) {h : G}
    (hh : h + h = 0) : ((A ×ˢ Y).filter fun p => p.2 - p.1 = h).card = 1 := by
  have := hT h
  rw [tilingCount_of_two_torsion A X Y hh] at this
  omega

/-- The pairs `(a, y)` with `y - a = 0` are the diagonal of `A ∩ Y`. -/
theorem card_filter_sub_eq_zero (A Y : Finset G) :
    ((A ×ˢ Y).filter fun p => p.2 - p.1 = 0).card = (A ∩ Y).card := by
  have hset : ((A ×ˢ Y).filter fun p => p.2 - p.1 = 0) = (A ∩ Y).image fun a => (a, a) := by
    ext ⟨a, y⟩
    simp only [mem_filter, mem_product, mem_image, mem_inter, sub_eq_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hy⟩, rfl⟩
      exact ⟨y, ⟨ha, hy⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨hb, hb'⟩, rfl, rfl⟩
      exact ⟨⟨hb, hb'⟩, rfl⟩
  rw [hset, card_image_of_injective _ fun a b e => (Prod.mk.inj e).1]

/-- The value at zero: `|A ∩ Y| = 1`. -/
theorem card_inter_eq_one_of_exactTiling {A X Y : Finset G} (hT : ExactTiling A X Y) :
    (A ∩ Y).card = 1 := by
  rw [← card_filter_sub_eq_zero A Y]
  exact card_third_eq_one_of_two_torsion hT (add_zero 0)

/-- `X` and `Y` are disjoint. -/
theorem disjoint_of_exactTiling {A X Y : Finset G} (hT : ExactTiling A X Y) : Disjoint X Y := by
  rw [Finset.disjoint_left]
  intro z hzX hzY
  obtain ⟨a, ha⟩ : (A ∩ Y).Nonempty := by
    rw [← Finset.card_pos, card_inter_eq_one_of_exactTiling hT]
    exact Nat.one_pos
  have haA : a ∈ A := (mem_inter.1 ha).1
  have h1 : 0 < ((A ×ˢ X).filter fun p => p.2 - p.1 = z - a).card :=
    Finset.card_pos.2 ⟨(a, z), by simp [haA, hzX]⟩
  have h3 : 0 < ((A ×ˢ Y).filter fun p => p.2 - p.1 = z - a).card :=
    Finset.card_pos.2 ⟨(a, z), by simp [haA, hzY]⟩
  have := hT (z - a)
  unfold tilingCount at this
  omega

/-- Lemma 4 of `DIRECT_FACTOR.md`: with distinct differences in `Y`, `|G[2]| ≤ |A|`. -/
theorem card_two_torsion_le_of_exactTiling [Fintype G] {A X Y : Finset G}
    (hT : ExactTiling A X Y) (hY : DistinctDiffs Y) :
    (univ.filter fun h : G => h + h = 0).card ≤ A.card := by
  set S := (A ×ˢ Y).filter fun p => (p.2 - p.1) + (p.2 - p.1) = 0 with hS
  -- every 2-torsion element is a difference `y - a` from `S`
  have hcover : (univ.filter fun h : G => h + h = 0) ⊆ S.image fun p => p.2 - p.1 := by
    intro h hh
    have hh' : h + h = 0 := (mem_filter.1 hh).2
    obtain ⟨p, hp⟩ : ((A ×ˢ Y).filter fun p => p.2 - p.1 = h).Nonempty := by
      rw [← Finset.card_pos, card_third_eq_one_of_two_torsion hT hh']
      exact Nat.one_pos
    rw [mem_filter] at hp
    refine mem_image.2 ⟨p, ?_, hp.2⟩
    rw [hS, mem_filter, hp.2]
    exact ⟨hp.1, hh'⟩
  -- `(a, y) ↦ a` is injective on `S`
  have hinj : Set.InjOn Prod.fst (S : Set (G × G)) := by
    rintro ⟨a, y⟩ hp ⟨b, y'⟩ hq (e : a = b)
    subst e
    simp only [hS, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hq
    by_contra hne
    have hyy : y ≠ y' := fun e => hne (by rw [e])
    have hdiff : y - y' = y' - y := by
      have e1 : y - y' = (y - a) - (y' - a) := by abel
      have e2 : y' - y = (y' - a) - (y - a) := by abel
      rw [e1, e2, sub_eq_sub_iff_add_eq_add, hp.2, hq.2]
    exact hyy (hY y hp.1.2 y' hq.1.2 y' hq.1.2 y hp.1.2 hyy hdiff).1
  have himg : S.image Prod.fst ⊆ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    exact (mem_product.1 (mem_filter.1 hp).1).1
  calc (univ.filter fun h : G => h + h = 0).card
      ≤ (S.image fun p => p.2 - p.1).card := card_le_card hcover
    _ ≤ S.card := card_image_le
    _ = (S.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ A.card := card_le_card himg

end ErdosSwarm.Erdos530ThreeType
