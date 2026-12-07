import ErdosSwarm

/-!
# Root-import checks for the finite graph criterion for Erdős #944

The last example recovers the one-edge criterion using the fact that any set of at most
one pair lies in a singleton when the vertex set is nonempty.
-/

open Erdos944 SimpleGraph ErdosSwarm.Erdos944.LargeK

universe u

example {V : Type u} (G : SimpleGraph V) (q m r : ℕ) :
    Hyp944 G q m r ↔
      Nat.card V = q * m + 1 ∧
      (∀ E : Set (Sym2 V), E.ncard ≤ r → ∀ s : Finset V,
        (G.deleteEdges E).IsIndepSet (s : Set V) → s.card ≤ q) ∧
      ∀ v : V, (G.induce {v}ᶜ).Colorable m := Iff.rfl

example {V : Type u} [Finite V] {G : SimpleGraph V} {q m r : ℕ}
    (h : Hyp944 G q m r) : G.IsErdos944 (m + 1) r :=
  isErdos944_of_hyp944 h

example {V : Type u} [Finite V] (G : SimpleGraph V) (q r : ℕ)
    (hedges : ∀ s : Finset V, s.card = q + 1 →
      r < (G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ s}).ncard)
    (E : Set (Sym2 V)) (hE : E.ncard ≤ r) (s : Finset V)
    (hs : (G.deleteEdges E).IsIndepSet (s : Set V)) : s.card ≤ q :=
  indep_le_of_edges G q r hedges E hE s hs

/-- Recover the singleton-deletion criterion from the general theorem. -/
example {V : Type u} [Fintype V] (G : SimpleGraph V) (q m : ℕ)
    (hcard : Fintype.card V = q * m + 1)
    (hindep : ∀ (e : Sym2 V) (s : Finset V), (G.deleteEdges {e}).IsIndepSet s → s.card ≤ q)
    (hcol : ∀ v : V, (G.induce {v}ᶜ).Colorable m) :
    G.IsErdos944 (m + 1) 1 := by
  apply isErdos944_of_hyp944 (q := q)
  refine ⟨by simpa only [Nat.card_eq_fintype_card] using hcard, ?_, hcol⟩
  intro E hE s hs
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have : Nonempty (Sym2 V) := ⟨s(v, v)⟩
  obtain ⟨e, hsub⟩ := (Set.ncard_le_one_iff_subset_singleton (Set.toFinite E)).mp hE
  apply hindep e s
  intro x hx y hy hne hadj
  exact hs hx hy hne (deleteEdges_anti hsub hadj)

#print axioms ErdosSwarm.Erdos944.LargeK.isErdos944_of_hyp944
#print axioms ErdosSwarm.Erdos944.LargeK.indep_le_of_edges
