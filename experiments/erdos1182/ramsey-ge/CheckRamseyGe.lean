import ErdosSwarm

/-!
# Check: Erdős #1182, `Erdos1182.erdos_1182.variants.ramsey_ge`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1182/ramsey-ge/CheckRamseyGe.lean`
-/

open SimpleGraph

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos1182.erdos_1182.variants.ramsey_ge :=
  @ErdosSwarm.Results.erdos_1182_variants_ramsey_ge

-- The same statement, written out token for token as in FC.
example {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G :=
  ErdosSwarm.Erdos1182.ramsey_ge G hG

-- The extremal colouring: on `Fin (2n - 2)` the split graph at `n - 1` has no triangle and its
-- complement contains no connected graph on `n` vertices.
example {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    ¬ ((⊤ : SimpleGraph (Fin 3)).IsContained (ErdosSwarm.Erdos1182.splitGraph (2 * n - 2) (n - 1)) ∨
      G.IsContained (ErdosSwarm.Erdos1182.splitGraph (2 * n - 2) (n - 1))ᶜ) :=
  ErdosSwarm.Erdos1182.not_mem_of_lt G hG (by
    obtain ⟨x⟩ := hG.nonempty
    have := x.pos
    omega)

-- The Ramsey set is nonempty for every `G` (so `graphRamsey` is a genuine minimum).
example {n : ℕ} (G : SimpleGraph (Fin n)) :
    {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}.Nonempty :=
  ErdosSwarm.Erdos1182.graphRamsey_set_nonempty G

-- Instances: `R(K₃, K₃) ≥ 5` and `R(K₃, K₄) ≥ 7`.
example : 5 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) :=
  ErdosSwarm.Erdos1182.ramsey_ge (n := 3) ⊤ connected_top

example : 7 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) :=
  ErdosSwarm.Erdos1182.ramsey_ge (n := 4) ⊤ connected_top

-- Instance: the path on 5 vertices gives `R(K₃, P₅) ≥ 9`.
example : 9 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) (pathGraph 5) :=
  ErdosSwarm.Erdos1182.ramsey_ge _ (pathGraph_connected 4)

#print axioms ErdosSwarm.Results.erdos_1182_variants_ramsey_ge
#print axioms ErdosSwarm.Erdos1182.ramsey_ge
#print axioms ErdosSwarm.Erdos1182.not_mem_of_lt
#print axioms ErdosSwarm.Erdos1182.graphRamsey_set_nonempty
