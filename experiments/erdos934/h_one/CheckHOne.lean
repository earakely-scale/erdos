import ErdosSwarm

/-!
# Check: Erdős #934, `erdos_934.variants.h_one`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos934/h_one/CheckHOne.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos934.erdos_934.variants.h_one :=
  ErdosSwarm.Results.erdos_934_variants_h_one

-- The same statement, written out token for token as in FC 934.lean.
section Literal

open Erdos934

example : ∀ d : ℕ, d ≠ 2 → h 1 d = d + 1 := ErdosSwarm.Results.erdos_934_variants_h_one

-- `h` unfolded: the least `m` such that every graph with at least `m` edges and maximum degree
-- at most `d` has two edges at distance at least `t`.
example (t d : ℕ) : h t d = sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t} := rfl

-- Small values.
example : h 1 0 = 1 := ErdosSwarm.Results.erdos_934_variants_h_one 0 (by decide)
example : h 1 1 = 2 := ErdosSwarm.Results.erdos_934_variants_h_one 1 (by decide)
example : h 1 3 = 4 := ErdosSwarm.Results.erdos_934_variants_h_one 3 (by decide)
example : h 1 100 = 101 := ErdosSwarm.Results.erdos_934_variants_h_one 100 (by decide)

-- For `t = 1`, far edges are two vertex-disjoint edges.
example {V : Type} (G : SimpleGraph V) :
    HasFarEdges G 1 ↔ ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
      u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x :=
  ErdosSwarm.Erdos934.hasFarEdges_one_iff G

-- The upper bound, for every graph on `Fin n`.
example {d : ℕ} (hd : d ≠ 2) {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hE : d + 1 ≤ G.edgeSet.ncard) :
    HasFarEdges G 1 :=
  ErdosSwarm.Erdos934.hasFarEdges_one hd G hdeg hE

-- The extremal star `K_{1,d}`: `d` edges, maximum degree `≤ d`, no two disjoint edges.
example (d : ℕ) : (ErdosSwarm.Erdos934.star d).edgeSet.ncard = d :=
  ErdosSwarm.Erdos934.star_ncard_edgeSet d
example (d : ℕ) (v : Fin (d + 1)) : ((ErdosSwarm.Erdos934.star d).neighborSet v).ncard ≤ d :=
  ErdosSwarm.Erdos934.star_ncard_neighborSet_le d v
example (d : ℕ) : ¬ HasFarEdges (ErdosSwarm.Erdos934.star d) 1 :=
  ErdosSwarm.Erdos934.star_not_hasFarEdges d

-- Why `d = 2` is excluded: the triangle has three edges, every vertex has degree 2, and no
-- two of its edges are disjoint, so `3 = d + 1` edges do not force far edges when `d = 2`.
example : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rfl
example (v : Fin 3) : ((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard = 2 := by
  rw [SimpleGraph.neighborSet_top, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card, Fintype.card_fin]
example : ¬ HasFarEdges (⊤ : SimpleGraph (Fin 3)) 1 := by
  rw [ErdosSwarm.Erdos934.hasFarEdges_one_iff]
  decide

end Literal

#print axioms ErdosSwarm.Results.erdos_934_variants_h_one
#print axioms ErdosSwarm.Erdos934.hasFarEdges_one
#print axioms ErdosSwarm.Erdos934.star_not_hasFarEdges
