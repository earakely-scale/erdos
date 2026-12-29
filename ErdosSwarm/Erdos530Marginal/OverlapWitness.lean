import ErdosSwarm.Erdos530Marginal.WitnessCount
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Counting recorded pairs in a clique overlap for Erdős #530

This proves the bound in §4(c) of
`experiments/erdos530/upper-marginal-sharp/terminal/CLIQUE_COVER.md`.
At a vertex `u`, each recorded pair witnesses at most three neighbours by
`card_le_three_mul_card_of_witnessed`. We count heavy neighbours only inside the overlap.

For two distinct maximal cliques, neither contains the other. We can therefore apply the
bound from each side, using the heavy neighbours and recorded pairs at the chosen vertex.
-/

namespace ErdosSwarm.Erdos530Marginal.WitnessCount

open Finset

/-- If every edge from `u` to `W` is present, and is heavy (its other end lies in `H`) or witnessed
by a pair of `P`, then `#W ≤ #(W ∩ H) + 3 · #P`. -/
theorem card_le_card_heavy_add_three_mul_of_adj {G : SimpleGraph ℕ} {u : ℕ} {W H : Finset ℕ}
    {P : Finset (ℕ × ℕ)} (hW : ∀ w ∈ W, G.Adj u w)
    (hG : ∀ w ∈ W, G.Adj u w → w ∈ H ∨ ∃ p ∈ P, Witnesses u p w) :
    #W ≤ #(W ∩ H) + 3 * #P := by
  rw [← card_inter_add_card_sdiff W H]
  refine Nat.add_le_add_left (card_le_three_mul_card_of_witnessed (v := u) fun w hw => ?_) _
  obtain ⟨hw, hH⟩ := mem_sdiff.1 hw
  exact (hG w hw (hW w hw)).resolve_left hH

/-- **CLIQUE_COVER §4(c).** Let `Q` be a clique and `u ∈ Q \ Q'`. If every edge from `u` to
`Q ∩ Q'` is heavy or witnessed by a pair of `P`, then `#(Q ∩ Q') ≤ #(Q ∩ Q' ∩ H) + 3 · #P`. -/
theorem card_inter_le_card_heavy_add_three_mul {G : SimpleGraph ℕ} {Q Q' H : Finset ℕ}
    {P : Finset (ℕ × ℕ)} (hQ : G.IsClique (Q : Set ℕ)) {u : ℕ} (hu : u ∈ Q) (hu' : u ∉ Q')
    (hG : ∀ w ∈ Q ∩ Q', G.Adj u w → w ∈ H ∨ ∃ p ∈ P, Witnesses u p w) :
    #(Q ∩ Q') ≤ #(Q ∩ Q' ∩ H) + 3 * #P := by
  refine card_le_card_heavy_add_three_mul_of_adj (G := G) (u := u) (fun w hw => ?_) hG
  obtain ⟨hwQ, hwQ'⟩ := mem_inter.1 hw
  exact hQ (mem_coe.2 hu) (mem_coe.2 hwQ) fun h => hu' (h ▸ hwQ')

/-- Two distinct maximal cliques `Q`, `Q'` have a vertex on each side of the overlap. If every edge
at a site `u` is heavy (`H u`) or witnessed by a pair of `P u`, both vertices satisfy the bound of
`card_inter_le_card_heavy_add_three_mul`. -/
theorem exists_card_inter_le_of_isMaximalClique {G : SimpleGraph ℕ} {Q Q' : Finset ℕ}
    (hQ : Maximal (fun S : Finset ℕ => G.IsClique (S : Set ℕ)) Q)
    (hQ' : Maximal (fun S : Finset ℕ => G.IsClique (S : Set ℕ)) Q') (hne : Q ≠ Q')
    (H : ℕ → Finset ℕ) (P : ℕ → Finset (ℕ × ℕ))
    (hG : ∀ u w, G.Adj u w → w ∈ H u ∨ ∃ p ∈ P u, Witnesses u p w) :
    (∃ u ∈ Q \ Q', #(Q ∩ Q') ≤ #(Q ∩ Q' ∩ H u) + 3 * #(P u)) ∧
      ∃ u ∈ Q' \ Q, #(Q ∩ Q') ≤ #(Q ∩ Q' ∩ H u) + 3 * #(P u) := by
  have h₁ : ¬ Q ⊆ Q' := fun h => hne (hQ.eq_of_le hQ'.prop h)
  have h₂ : ¬ Q' ⊆ Q := fun h => hne (hQ'.eq_of_le hQ.prop h).symm
  obtain ⟨u, hu, hu'⟩ := not_subset.1 h₁
  obtain ⟨v, hv, hv'⟩ := not_subset.1 h₂
  refine ⟨⟨u, mem_sdiff.2 ⟨hu, hu'⟩, ?_⟩, v, mem_sdiff.2 ⟨hv, hv'⟩, ?_⟩
  · exact card_inter_le_card_heavy_add_three_mul hQ.prop hu hu' fun w _ => hG u w
  · rw [inter_comm Q Q']
    exact card_inter_le_card_heavy_add_three_mul hQ'.prop hv hv' fun w _ => hG v w

end ErdosSwarm.Erdos530Marginal.WitnessCount
