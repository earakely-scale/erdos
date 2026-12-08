import ErdosSwarm

/-!
# Check: Erdős #629, `erdos_629.variants.property_b` (`m(k) ≤ n(k) ≤ 2 m(k)`, Erdős–Rubin–Taylor)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos629/property_b/CheckPropertyB.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos629.erdos_629.variants.property_b :=
  ErdosSwarm.Results.erdos_629_variants_property_b

-- The same statement, written out as in FC 629.lean, and the definitions unfolded.
section Literal

open Erdos629 SimpleGraph

example (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat :=
  ErdosSwarm.Results.erdos_629_variants_property_b k hk

example (k : ℕ) : n k =
    sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber} := rfl
example (r k : ℕ) : Hypergraph.minChromaticEdges r k =
    ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
      (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞) := rfl
example {V : Type} (H : Finset (Finset V)) (k : ℕ) : H.HasHypergraphChromaticNumber k ↔
    (∃ c : V → Fin k, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) ∧
      ∀ j < k, ¬ ∃ c : V → Fin j, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := Iff.rfl

end Literal

open SimpleGraph ErdosSwarm.Erdos629

-- `m(k)` is finite and `n(k)` is attained.
example (k : ℕ) (hk : 2 ≤ k) : Hypergraph.minChromaticEdges k 3 ≠ ⊤ :=
  minChromaticEdges_ne_top hk
example (k : ℕ) : ∃ G : SimpleGraph (Fin (Erdos629.n k)), G.Colorable 2 ∧
    k < G.listChromaticNumber := n_mem k

-- The two halves in `ℕ∞`, and the explicit constructions.
example (k : ℕ) (hk : 2 ≤ k) : Hypergraph.minChromaticEdges k 3 ≤ Erdos629.n k :=
  minChromaticEdges_le_n hk
example (k N : ℕ) (H : Finset (Finset (Fin N))) (hu : H.IsUniform k)
    (hnc : ¬ H.HypergraphColorable 2) : Erdos629.n k ≤ 2 * H.card :=
  n_le_two_mul_card H hu hnc
example (k : ℕ) : ¬ ((Finset.range (2 * k - 1)).powersetCard k).HypergraphColorable 2 :=
  not_hypergraphColorable_two_powersetCard k
example {V : Type} (H : Finset (Finset V)) (hcard : ∀ e ∈ H, 2 ≤ e.card)
    (hH : ¬ H.HypergraphColorable 2) : ∃ H' ⊆ H, H'.HasHypergraphChromaticNumber 3 :=
  exists_subset_hasHypergraphChromaticNumber_three H hcard hH

-- Specializations: `k = 2` and `k = 3`.
example : (Hypergraph.minChromaticEdges 2 3).toNat ≤ Erdos629.n 2 ∧
    Erdos629.n 2 ≤ 2 * (Hypergraph.minChromaticEdges 2 3).toNat :=
  property_b 2 le_rfl
example : (Hypergraph.minChromaticEdges 3 3).toNat ≤ Erdos629.n 3 ∧
    Erdos629.n 3 ≤ 2 * (Hypergraph.minChromaticEdges 3 3).toNat :=
  property_b 3 (by norm_num)
-- With the accepted `n(2) = 6`: `m(2) ≤ 6` and `3 ≤ m(2)`.
example : (Hypergraph.minChromaticEdges 2 3).toNat ≤ 6 ∧
    3 ≤ (Hypergraph.minChromaticEdges 2 3).toNat := by
  have h := property_b 2 le_rfl
  rw [n_two_eq] at h
  omega

#print axioms ErdosSwarm.Results.erdos_629_variants_property_b
#print axioms ErdosSwarm.Erdos629.minChromaticEdges_ne_top
