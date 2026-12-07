import Mathlib

/-!
# Rank two on at most `2s + 1` points: a star with `s + 1` edges

`exists_star_of_sq_add_half_lt_card` is the upper half of the sharp rank-two threshold on a small
ground set. Let `T` be a family of two-element subsets of a finset `V` with `#V ≤ 2s + 1` and
`s² + ⌊s/2⌋ < #T`. Then some point `x ∈ V` lies on `s + 1` members of `T`, and those `s + 1`
members form a sunflower with kernel `{x}`. The statement allows any ground type `α`.

Proof (incidence counting, `exists_lt_card_filter_mem`). Count the pairs `(x, A)` with
`x ∈ A ∈ T`. Each member contributes 2, so the total is `2 #T ≥ 2s² + 2⌊s/2⌋ + 2 ≥ 2s² + s + 1`.
If every point of `V` were on at most `s` members, the total would be at most
`s #V ≤ s(2s + 1) = 2s² + s`. So some point has degree at least `s + 1`. Any `s + 1` of its
members are distinct two-element sets through `x`, so they pairwise meet exactly in `{x}`.

For larger ground sets the statement can fail: two disjoint copies of `K_(2d+1)` (the accepted
`twoOddCliques`) have no `(2d+1)`-petal sunflower and use `4d + 2` points. This module makes no
claim about `Erdos20.f` itself.
-/

namespace ErdosSwarm.Erdos20

open Finset

/-- Two distinct two-element sets through a common point meet exactly in that point. -/
private theorem inter_eq_singleton_of_card_two' {α : Type*} [DecidableEq α] {A B : Finset α}
    {x : α} (hA : A.card = 2) (hB : B.card = 2) (hxA : x ∈ A) (hxB : x ∈ B) (hne : A ≠ B) :
    A ∩ B = {x} := by
  have hle : (A ∩ B).card ≤ 1 := by
    by_contra h
    apply hne
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h1.symm.trans h2
  have hx : x ∈ A ∩ B := mem_inter.mpr ⟨hxA, hxB⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => card_le_one.mp hle y hy x hx⟩

/-- **Degree count.** If `T` consists of two-element subsets of `V`, `#V ≤ 2s + 1` and
`s² + ⌊s/2⌋ < #T`, then some point of `V` lies on more than `s` members of `T`. -/
theorem exists_lt_card_filter_mem {α : Type*} [DecidableEq α] {V : Finset α}
    {T : Finset (Finset α)} {s : ℕ} (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 2 * s + 1)
    (hcard : s ^ 2 + s / 2 < T.card) :
    ∃ x ∈ V, s < (T.filter (x ∈ ·)).card := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have hle : ∑ t ∈ T, (V ∩ t).card ≤ V.card * s := sum_card_inter_le h
  have hsum : ∑ t ∈ T, (V ∩ t).card = T.card * 2 := by
    rw [sum_const_nat]
    intro t ht
    obtain ⟨htV, ht2⟩ := mem_powersetCard.mp (hT ht)
    rw [inter_eq_right.mpr htV, ht2]
  have hVs : V.card * s ≤ (2 * s + 1) * s := Nat.mul_le_mul_right s hV
  have hring : (2 * s + 1) * s = 2 * s ^ 2 + s := by ring
  have htwo : s ≤ 2 * (s / 2) + 1 := by omega
  omega

/-- **Star.** If `T` consists of two-element subsets of `V`, `#V ≤ 2s + 1` and
`s² + ⌊s/2⌋ < #T`, then `T` contains `s + 1` members through one point `x ∈ V`. Distinct
members among them meet exactly in `{x}`, so they form an `(s + 1)`-petal sunflower. -/
theorem exists_star_of_sq_add_half_lt_card {α : Type*} [DecidableEq α] {V : Finset α}
    {T : Finset (Finset α)} {s : ℕ} (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 2 * s + 1)
    (hcard : s ^ 2 + s / 2 < T.card) :
    ∃ G ⊆ T, G.card = s + 1 ∧ ∃ x ∈ V, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = {x} := by
  obtain ⟨x, hxV, hx⟩ := exists_lt_card_filter_mem hT hV hcard
  obtain ⟨G, hGsub, hGcard⟩ :=
    exists_subset_card_eq (show s + 1 ≤ (T.filter (x ∈ ·)).card by omega)
  refine ⟨G, hGsub.trans (filter_subset _ _), hGcard, x, hxV, ?_⟩
  intro A hA B hB hAB
  obtain ⟨hAT, hxA⟩ := mem_filter.mp (hGsub hA)
  obtain ⟨hBT, hxB⟩ := mem_filter.mp (hGsub hB)
  exact inter_eq_singleton_of_card_two' (mem_powersetCard.mp (hT hAT)).2
    (mem_powersetCard.mp (hT hBT)).2 hxA hxB hAB

end ErdosSwarm.Erdos20
