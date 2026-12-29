import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Erdős #530 — recorded pairs at a fixed vertex

In §4(b) of `experiments/erdos530/upper-marginal-sharp/terminal/CLIQUE_COVER.md`,
each edge at `v` is heavy or has a recorded pair as a witness. For a fixed pair, each
of the three additive relations determines the other endpoint. Thus a vertex of degree
`D` with `h` heavy edges needs at least `(D - h) / 3` distinct recorded pairs.
-/

namespace ErdosSwarm.Erdos530Marginal.WitnessCount

open Finset

/-- The pair `p` witnesses the edge between `v` and `w` by an additive relation. -/
def Witnesses (v : ℕ) (p : ℕ × ℕ) (w : ℕ) : Prop :=
  v + w = p.1 + p.2 ∨ w + p.1 = v + p.2 ∨ v + p.1 = w + p.2

/-- Each recorded pair accounts for at most three sites in `N`. -/
theorem card_le_three_mul_card_of_witnessed {v : ℕ} {N : Finset ℕ} {P : Finset (ℕ × ℕ)}
    (hN : ∀ w ∈ N, ∃ p ∈ P, Witnesses v p w) : #N ≤ 3 * #P := by
  -- Truncated subtraction can add zero as a spurious candidate, so we only use containment.
  let candidates (p : ℕ × ℕ) : Finset ℕ :=
    {p.1 + p.2 - v, v + p.2 - p.1, v + p.1 - p.2}
  have hsub : N ⊆ P.biUnion candidates := by
    intro w hw
    obtain ⟨p, hp, hpw⟩ := hN w hw
    refine mem_biUnion.2 ⟨p, hp, ?_⟩
    simp only [candidates, mem_insert, mem_singleton]
    rcases hpw with h | h | h <;> omega
  calc
    #N ≤ #(P.biUnion candidates) := card_le_card hsub
    _ ≤ #P * 3 := card_biUnion_le_card_mul _ _ _ fun _ _ => card_le_three
    _ = 3 * #P := mul_comm _ _

/-- Count heavy neighbours in `H` separately and cover the remaining neighbours by `P`. -/
theorem degree_le_card_heavy_add_three_mul (G : SimpleGraph ℕ) [DecidableRel G.Adj] {v : ℕ}
    [Fintype (G.neighborSet v)] (H : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hG : ∀ w, G.Adj v w → w ∈ H ∨ ∃ p ∈ P, Witnesses v p w) :
    G.degree v ≤ #H + 3 * #P := by
  rw [← G.card_neighborFinset_eq_degree, add_comm]
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ?_ _)
  refine card_le_three_mul_card_of_witnessed (v := v) fun w hw => ?_
  obtain ⟨hw, hH⟩ := mem_sdiff.1 hw
  exact (hG w ((G.mem_neighborFinset v w).1 hw)).resolve_left hH

end ErdosSwarm.Erdos530Marginal.WitnessCount
