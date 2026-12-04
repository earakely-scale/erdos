import ErdosSwarm.Erdos530Gap.RefinementCounts
import ErdosSwarm.Erdos530Gap103.Data

/-!
# Ordered edges and edge-free quadruples in a terminal graph for Erdős #530

Section 1 of `experiments/erdos530/upper-new-cover/NOTES.md` counts these on the
whole live set of the five-rule refinement.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting

/-- At each live vertex, distinct neighbours give distinct incident stored edges. -/
private lemma adjacentPairs_card_le (s : State) {l : ℕ} (he : Bounded s.edges 1 l) :
    (adjacentPairs s.leaf.graph s.live).card ≤ s.live.card * l := by
  classical
  have degree (x : ℕ) : (s.live.filter (s.leaf.graph.Adj x)).card ≤ l := by
    apply le_trans _ (he {x} (card_singleton x))
    apply card_le_card_of_injOn (fun y => {y, x})
    · intro y hy
      have hxy : s.leaf.graph.Adj x y := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨by simpa only [pair_comm y x] using hxy.2, by simp⟩
    · intro y hy z _ heq
      have hxy : s.leaf.graph.Adj x y := (mem_filter.mp hy).2
      exact (insert_inj (notMem_singleton.mpr hxy.1.symm)).mp heq
  calc
    _ = ∑ x ∈ s.live, (s.live.filter (s.leaf.graph.Adj x)).card := by
      simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ s.live, l := sum_le_sum fun x _ => degree x
    _ = _ := by simp

-- The plan specifies a Sidon subset of C. The terminal degree bounds hold for every run.
set_option linter.unusedVariables false in
/-- On the entire live set, the first rule bounds ordered adjacent pairs.
Every edge-free quadruple is active or contains a stored triple. -/
theorem leaf_census (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    let s := (follow C l I).1
    (adjacentPairs s.leaf.graph s.live).card ≤ C.card * l ∧
      4 * (edgeFreeQuadruples s.leaf.graph s.live).card ≤ C.card * (l ^ 3 + 8 * l ^ 2) := by
  classical
  let s := (follow C l I).1
  let Q := edgeFreeQuadruples s.leaf.graph s.live
  obtain ⟨hs, hC, stop, _⟩ := follow_terminal_bounds C I l hl
  refine ⟨(adjacentPairs_card_le s (edge_degree_of_query_eq_none hs stop)).trans
    (Nat.mul_le_mul_right _ (card_le_card hC)), ?_⟩
  have hQ : Q ⊆ additiveQuadruples s.live := filter_subset _ _
  have hcard : (Q.image quadSupport).card = Q.card := card_image_of_injOn
    ((injOn_of_card_image_eq (card_quads s.live)).mono hQ)
  change 4 * Q.card ≤ _
  rw [← hcard]
  apply (terminal_quadruple_bound hs stop (image_subset_image hQ) ?_).trans
    (Nat.mul_le_mul_right _ (card_le_card hC))
  intro t ht
  obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := mem_image.mp ht
  exact (mem_filter.mp hq).2

end ErdosSwarm.Erdos530Gap103
