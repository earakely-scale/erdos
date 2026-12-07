import ErdosSwarm

/-!
Check for `ErdosSwarm.Erdos944.isErdos944_one_of_indep` (ErdosSwarm/Erdos944Criterion.lean).
Run from the repository root: `lake env lean experiments/erdos944/criterion/CheckCriterion.lean`.
-/

open Erdos944

universe u

/-- The task's displayed statement, token for token, closed by the root-imported theorem. -/
example {V : Type u} [Fintype V] (G : SimpleGraph V) (q m : ℕ)
    (hcard : Fintype.card V = q * m + 1)
    (hindep : ∀ (e : Sym2 V) (s : Finset V), (G.deleteEdges {e}).IsIndepSet s → s.card ≤ q)
    (hcol : ∀ v : V, (G.induce {v}ᶜ).Colorable m) :
    G.IsErdos944 (m + 1) 1 :=
  ErdosSwarm.Erdos944.isErdos944_one_of_indep G q m hcard hindep hcol

/-- The conclusion is FC's predicate (not a local copy). -/
example {V : Type u} [Fintype V] (G : SimpleGraph V) (q m : ℕ)
    (hcard : Fintype.card V = q * m + 1)
    (hindep : ∀ (e : Sym2 V) (s : Finset V), (G.deleteEdges {e}).IsIndepSet s → s.card ≤ q)
    (hcol : ∀ v : V, (G.induce {v}ᶜ).Colorable m) :
    _root_.Erdos944.SimpleGraph.IsErdos944 G (m + 1) 1 :=
  ErdosSwarm.Erdos944.isErdos944_one_of_indep G q m hcard hindep hcol

/-- The hypotheses are satisfiable: the one-vertex graph (q = 1, m = 0) is `IsErdos944 1 1`. -/
example : (⊥ : SimpleGraph (Fin 1)).IsErdos944 1 1 :=
  ErdosSwarm.Erdos944.isErdos944_one_of_indep ⊥ 1 0 rfl
    (fun _ s _ => (Finset.card_le_univ s).trans (by simp))
    (fun v => by
      have : IsEmpty ({v}ᶜ : Set (Fin 1)) :=
        ⟨fun w => w.2 (Subsingleton.elim (α := Fin 1) w.1 v)⟩
      exact SimpleGraph.Colorable.of_isEmpty 0)

#print axioms ErdosSwarm.Erdos944.isErdos944_one_of_indep
#print axioms ErdosSwarm.Erdos944.not_colorable_of_indep_le
#print axioms ErdosSwarm.Erdos944.colorable_succ_of_induce_compl
