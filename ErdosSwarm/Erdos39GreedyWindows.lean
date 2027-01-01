import ErdosSwarm.Erdos39GreedyTriples

/-!
# Ordered witnesses in a greedy Sidon prefix

Most integers skipped by the scan have six distinct witnesses in the cube
of the prefix. We count these in an arbitrary set of target values.
-/

namespace ErdosSwarm.Erdos39

open Finset

/-- The two largest entries minus the smallest, including ties. -/
def tripleOutput (t : ℕ × ℕ × ℕ) : ℕ :=
  t.1 + t.2.1 + t.2.2 - 2 * min t.1 (min t.2.1 t.2.2)

/-- Number of ordered triples whose output belongs to a given window. -/
def windowCount (S W : Finset ℕ) : ℕ :=
  #{t ∈ S ×ˢ (S ×ˢ S) | tripleOutput t ∈ W}

private theorem six_permutations {S : Finset ℕ} {x a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c)
    (he : x + a = b + c) :
    6 ≤ #{t ∈ S ×ˢ (S ×ˢ S) | tripleOutput t = x} := by
  let U : Finset (ℕ × ℕ × ℕ) := {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
  have size : U.card = 6 := by
    simp [U, hab.ne, hab.ne', hbc.ne, hbc.ne', (hab.trans hbc).ne, (hab.trans hbc).ne']
  rw [← size]
  apply card_le_card
  intro t ht
  simp only [U, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine mem_filter.mpr ⟨by simp [ha, hb, hc], ?_⟩ <;> unfold tripleOutput <;> dsimp <;> omega

/-- Each exceptional target is either a chosen point or of the form
`2b - a`. Outside these two sets we can count six permutations. -/
theorem greedy_window_bound {N : ℕ} {W : Finset ℕ} (hW : W ⊆ Icc 1 N) :
    6 * W.card ≤ windowCount (greedySidonStage N) W +
      6 * ((greedySidonStage N).card ^ 2 + (greedySidonStage N).card) := by
  let S := greedySidonStage N
  let D := (S ×ˢ S).image fun p => 2 * p.2 - p.1
  let G := W \ (D ∪ S)
  have hG : G ⊆ W := sdiff_subset
  have exc : W.card ≤ G.card + (S.card ^ 2 + S.card) := by
    have hd : D.card ≤ S.card ^ 2 :=
      card_image_le.trans (by rw [card_product, sq])
    exact card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left ((card_union_le D S).trans (Nat.add_le_add_right hd _)) _)
  have many : 6 * G.card ≤ windowCount S W := by
    unfold windowCount
    rw [← sum_card_fiberwise_eq_card_filter]
    calc
      _ = ∑ _x ∈ G, 6 := by simp [mul_comm]
      _ ≤ ∑ x ∈ G, #{t ∈ S ×ˢ (S ×ˢ S) | tripleOutput t = x} := by
        apply sum_le_sum
        intro x hx
        have out := (mem_sdiff.mp hx).2
        obtain ⟨a, ha, b, hb, c, hc, ab, bc, _, e⟩ :=
          exists_ordered_triple_of_greedy_skip (hW (hG hx)) (fun h => out (mem_union_right D h))
        refine six_permutations ha hb hc ab (bc.lt_of_ne ?_) e
        rintro rfl
        apply out
        exact mem_union_left S (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, by
          change 2 * b - a = x
          omega⟩)
      _ ≤ _ := sum_le_sum_of_subset hG
  exact (Nat.mul_le_mul_left 6 exc).trans (by rw [mul_add]; exact Nat.add_le_add_right many _)

end ErdosSwarm.Erdos39
