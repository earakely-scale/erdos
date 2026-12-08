import ErdosSwarm

/-!
# Checks for Czipszer's bound in Erdős #767

The Results entry has the FC type, written out below. The degree lemma and the edge bound hold for
any finite vertex type. `g k 0 = 0`, `g 0 n ≤ n`, every forest on `V` has at most `|V|` edges, and
`K₆` (15 edges, more than `2 · 6`) has a cycle with a chord at one cycle vertex.
-/

open Finset SimpleGraph Erdos767 ErdosSwarm.Erdos767

example : type_of% @_root_.Erdos767.erdos_767.variants.czipszer :=
  ErdosSwarm.Results.erdos_767_variants_czipszer

example (k n : ℕ) : g k n ≤ (k + 1) * n :=
  ErdosSwarm.Results.erdos_767_variants_czipszer k n

-- the degree lemma
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hG : ¬ HasCycleWithIncidentChords G k) {s : Finset V} (hs : s.Nonempty) :
    ∃ u ∈ s, #{z ∈ s | G.Adj u z} ≤ k + 1 :=
  exists_card_neighbors_le k hG hs

-- the edge bound for any finite vertex type
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hG : ¬ HasCycleWithIncidentChords G k) :
    #G.edgeFinset ≤ (k + 1) * Fintype.card V :=
  card_edgeFinset_le k hG

-- `n = 0`
example (k : ℕ) : g k 0 = 0 := by
  have := czipszer k 0
  omega

-- `k = 0`
example (n : ℕ) : g 0 n ≤ n := by
  simpa using czipszer 0 n

-- `k = 0` for a forest: no cycle at all, so at most `|V|` edges
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    #G.edgeFinset ≤ Fintype.card V := by
  have h : ¬ HasCycleWithIncidentChords G 0 := by
    rintro ⟨v, c, hc, -⟩
    exact hG c hc
  simpa using card_edgeFinset_le 0 h

-- `K₆` has `15 > 2 · 6` edges, so it has a cycle with a chord at one cycle vertex
example : HasCycleWithIncidentChords (⊤ : SimpleGraph (Fin 6)) 1 := by
  classical
  by_contra h
  have hb := card_edgeFinset_le 1 h
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hb
  revert hb
  decide

#print axioms ErdosSwarm.Erdos767.exists_card_neighbors_le
#print axioms ErdosSwarm.Erdos767.card_edgesIn_le
#print axioms ErdosSwarm.Erdos767.card_edgeFinset_le
#print axioms ErdosSwarm.Erdos767.czipszer
#print axioms ErdosSwarm.Results.erdos_767_variants_czipszer
