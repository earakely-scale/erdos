import ErdosSwarm

/-! Root-import checks for the rank-two star bound on at most `2s + 1` ground points. -/

namespace CheckSmallGround

open Finset ErdosSwarm.Erdos20

/-- The statement of t-f07d644e24 as written, for all `1 ≤ s`. The export drops `1 ≤ s`. -/
example : ∀ {α : Type*} [DecidableEq α] (V : Finset α) (T : Finset (Finset α)) (s : ℕ),
    1 ≤ s → T ⊆ V.powersetCard 2 → s ^ 2 + s / 2 < T.card → V.card ≤ 2 * s + 1 →
    ∃ G ⊆ T, G.card = s + 1 ∧ ∃ x ∈ V, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = {x} :=
  fun _ _ _ _ hT hcard hV => exists_star_of_sq_add_half_lt_card hT hV hcard

/-- The degree count behind it. -/
example {α : Type*} [DecidableEq α] {V : Finset α} {T : Finset (Finset α)} {s : ℕ}
    (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 2 * s + 1) (hcard : s ^ 2 + s / 2 < T.card) :
    ∃ x ∈ V, s < (T.filter (x ∈ ·)).card :=
  exists_lt_card_filter_mem hT hV hcard

/-- `s = 1`: two edges on at most three points share a point. -/
example {α : Type*} [DecidableEq α] {V : Finset α} {T : Finset (Finset α)}
    (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 3) (hcard : 2 ≤ T.card) :
    ∃ G ⊆ T, G.card = 2 ∧ ∃ x ∈ V, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = {x} :=
  exists_star_of_sq_add_half_lt_card (s := 1) hT hV (by omega)

/-- `s = 3`: eleven edges on at most seven points contain a four-edge star. -/
example {α : Type*} [DecidableEq α] {V : Finset α} {T : Finset (Finset α)}
    (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 7) (hcard : 11 ≤ T.card) :
    ∃ G ⊆ T, G.card = 4 ∧ ∃ x ∈ V, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = {x} :=
  exists_star_of_sq_add_half_lt_card (s := 3) hT hV (by omega)

/-- `s = 5`: twenty-eight edges on at most eleven points contain a six-edge star. -/
example {α : Type*} [DecidableEq α] {V : Finset α} {T : Finset (Finset α)}
    (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 11) (hcard : 28 ≤ T.card) :
    ∃ G ⊆ T, G.card = 6 ∧ ∃ x ∈ V, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = {x} :=
  exists_star_of_sq_add_half_lt_card (s := 5) hT hV (by omega)

/-- The `s = 3` case in the sunflower form of `exists_finset_sunflower_three_of_seven_le`. -/
example {α : Type*} [DecidableEq α] {V : Finset α} {T : Finset (Finset α)}
    (hT : T ⊆ V.powersetCard 2) (hV : V.card ≤ 7) (hcard : 11 ≤ T.card) :
    ∃ G ⊆ T, G.card = 4 ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  obtain ⟨G, hG, hGc, x, -, hx⟩ := exists_star_of_sq_add_half_lt_card (s := 3) hT hV (by omega)
  exact ⟨G, hG, hGc, {x}, hx⟩

/-- A concrete instance: the 21 edges of `K₇` contain a four-edge star. -/
example : ∃ G ⊆ (univ : Finset (Fin 7)).powersetCard 2, G.card = 4 ∧
    ∃ x ∈ (univ : Finset (Fin 7)), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = {x} :=
  exists_star_of_sq_add_half_lt_card (s := 3) subset_rfl (by simp)
    (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)

#print axioms ErdosSwarm.Erdos20.exists_lt_card_filter_mem
#print axioms ErdosSwarm.Erdos20.exists_star_of_sq_add_half_lt_card

end CheckSmallGround
