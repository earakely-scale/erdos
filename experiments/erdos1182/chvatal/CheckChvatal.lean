import ErdosSwarm

/-!
# Check: Erdős #1182, `Erdos1182.erdos_1182.variants.chvatal` and `variants.F_ge_pred`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1182/chvatal/CheckChvatal.lean`
-/

open SimpleGraph

-- The FC statements, taken verbatim by `type_of%` with `_root_`-qualified names.
example : type_of% @_root_.Erdos1182.erdos_1182.variants.chvatal :=
  @ErdosSwarm.Results.erdos_1182_variants_chvatal

example : type_of% @_root_.Erdos1182.erdos_1182.variants.F_ge_pred :=
  @ErdosSwarm.Results.erdos_1182_variants_F_ge_pred

-- The same statements, written out token for token as in FC.
example {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Erdos1182.IsTriangleGood T :=
  ErdosSwarm.Erdos1182.chvatal T hT

example {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ Erdos1182.F n :=
  ErdosSwarm.Erdos1182.F_ge_pred hn

-- `IsTriangleGood` unfolds to the Ramsey number `R(K₃, T) = 2n - 1`.
example {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) T = 2 * n - 1 :=
  ErdosSwarm.Erdos1182.chvatal T hT

-- The key step: every colouring of `Fin (2n - 1)` has a triangle in `C` or the tree in `Cᶜ`.
example {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (C : SimpleGraph (Fin (2 * n - 1))) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ T.IsContained Cᶜ :=
  ErdosSwarm.Erdos1182.top_three_or_tree T hT C

-- Greedy embedding: a tree on `m + 1` vertices sits in every graph of minimum degree `m`.
-- Instance: the star `K_{1,3}` sits in `K₄`.
example : (starGraph (0 : Fin 4)).IsContained (⊤ : SimpleGraph (Fin 4)) :=
  ErdosSwarm.Erdos1182.isTree_isContained_of_le_degree 3 _ (isTree_starGraph 0)
    (by simp) ⊤ fun w => (IsRegularOfDegree.top.degree_eq w).ge

-- Instances: the stars `K_{1,3}` and `K_{1,4}` give `R(K₃, K_{1,3}) = 7`, `R(K₃, K_{1,4}) = 9`.
example : SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) (starGraph (0 : Fin 4)) = 7 :=
  ErdosSwarm.Erdos1182.chvatal _ (isTree_starGraph 0)

example : SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) (starGraph (0 : Fin 5)) = 9 :=
  ErdosSwarm.Erdos1182.chvatal _ (isTree_starGraph 0)

-- A single edge (`K₂`, a tree) gives `R(K₃, K₂) = 3`.
example : SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)) = 3 :=
  ErdosSwarm.Erdos1182.chvatal _ (by
    rw [show (⊤ : SimpleGraph (Fin 2)) = starGraph 0 by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [starGraph_adj]]
    exact isTree_starGraph 0)

-- Instances of `F_ge_pred`: `1 ≤ F 2` and `4 ≤ F 5`.
example : 1 ≤ Erdos1182.F 2 := ErdosSwarm.Erdos1182.F_ge_pred (n := 2) le_rfl
example : 4 ≤ Erdos1182.F 5 := ErdosSwarm.Erdos1182.F_ge_pred (n := 5) (by norm_num)

#print axioms ErdosSwarm.Results.erdos_1182_variants_chvatal
#print axioms ErdosSwarm.Results.erdos_1182_variants_F_ge_pred
#print axioms ErdosSwarm.Erdos1182.top_three_or_tree
#print axioms ErdosSwarm.Erdos1182.isTree_isContained_of_le_degree
