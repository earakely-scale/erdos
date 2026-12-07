import ErdosSwarm

/-!
# Check: Erdős #629, `erdos_629.variants.n_two` (`n(2) = 6`, Erdős–Rubin–Taylor)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos629/n_two/CheckNTwo.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos629.erdos_629.variants.n_two :=
  ErdosSwarm.Results.erdos_629_variants_n_two

-- The same statement, written out as in FC 629.lean, and the definitions unfolded.
section Literal

open Erdos629 SimpleGraph

example : n 2 = 6 := ErdosSwarm.Results.erdos_629_variants_n_two

example (k : ℕ) : n k =
    sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber} := rfl
example {V : Type} (G : SimpleGraph V) (k : ℕ) : G.IsKChoosable k ↔
    ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := Iff.rfl
example {V : Type} (G : SimpleGraph V) :
    G.listChromaticNumber = sInf {k : ℕ | G.IsKChoosable k} := rfl

end Literal

open SimpleGraph ErdosSwarm.Erdos629

-- Upper bound: `K₃,₃` on `Fin 6` is bipartite, and the Erdős–Rubin–Taylor lists defeat it.
example : k33.Colorable 2 := k33_colorable
example : k33.Adj 0 3 ∧ k33.Adj 2 5 ∧ ¬ k33.Adj 0 1 ∧ ¬ k33.Adj 3 5 := by decide
example : (∀ i, (ertLists i).card = 2) ∧ ertLists 0 = {1, 2} ∧ ertLists 4 = {1, 3} ∧
    ertLists 5 = {2, 3} := by decide
example : ¬ k33.IsKChoosable 2 := not_isKChoosable_two_k33
example : ¬ k33.IsKChoosable 1 := not_isKChoosable_k33_of_le_two (by norm_num)
example : k33.IsKChoosable 6 := isKChoosable_of_card_le k33 (by simp)
example : 2 < k33.listChromaticNumber := two_lt_listChromaticNumber_k33
example : Erdos629.n 2 ≤ 6 := Erdos629.n_le k33 k33_colorable two_lt_listChromaticNumber_k33

-- Hall's step for any graph: at most `k` vertices make it `k`-choosable.
example : (completeBipartiteGraph (Fin 2) (Fin 3)).IsKChoosable 5 :=
  isKChoosable_of_card_le _ (by simp)

-- Lower bound on instances: `K₂,₃` (two vertices on one side, three on the other) and the star
-- `K₁,₄` (one centre, four leaves) are `2`-choosable.
example : (completeBipartiteGraph (Fin 2) (Fin 3)).IsKChoosable 2 :=
  isKChoosable_two_of_card_le_five _
    (by simpa using (CompleteBipartiteGraph.bicoloring _ _).colorable) (by simp)
example : (completeBipartiteGraph (Fin 1) (Fin 4)).IsKChoosable 2 :=
  isKChoosable_two_of_card_le_five _
    (by simpa using (CompleteBipartiteGraph.bicoloring _ _).colorable) (by simp)

-- The pigeonhole step: with disjoint lists `{1, 2}`, `{3, 4}` and three lists to avoid, a pair
-- survives.
example : ∃ x ∈ ({1, 2} : Finset ℕ), ∃ y ∈ ({3, 4} : Finset ℕ),
    ∀ t ∈ (Finset.univ : Finset (Fin 3)),
      ¬ (![{1, 3}, {1, 4}, {2, 3}] : Fin 3 → Finset ℕ) t ⊆ {x, y} :=
  exists_pair_not_subset _ (by simp) (by decide) (by decide) _ (by decide)

-- So no bipartite graph on at most five vertices has `χ_L > 2`.
example (m : ℕ) (hm : m ≤ 5) (G : SimpleGraph (Fin m)) (hG : G.Colorable 2) :
    G.listChromaticNumber ≤ 2 :=
  Nat.sInf_le (isKChoosable_two_of_card_le_five G hG (by simpa using hm))

#print axioms ErdosSwarm.Results.erdos_629_variants_n_two
