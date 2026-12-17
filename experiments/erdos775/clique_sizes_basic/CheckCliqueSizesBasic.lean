import ErdosSwarm

/-!
# Fixture: basic facts about `cliqueSizes` (Erdős #775)

Restates the four theorems of `ErdosSwarm.Erdos775CliqueSizesBasic` with their exact signatures,
and computes `#cliqueSizes ⊤ = 1` on `Fin 3`.
-/

example {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    SimpleGraph.cliqueSizes G ⊆ Set.Icc 1 n :=
  ErdosSwarm.Erdos775CliqueSizesBasic.cliqueSizes_subset_Icc hn G

example {n : ℕ} (G : SimpleGraph (Fin n)) :
    (SimpleGraph.cliqueSizes G).Nonempty :=
  ErdosSwarm.Erdos775CliqueSizesBasic.cliqueSizes_nonempty G

example {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    1 ≤ (SimpleGraph.cliqueSizes G).ncard ∧ (SimpleGraph.cliqueSizes G).ncard ≤ n :=
  ErdosSwarm.Erdos775CliqueSizesBasic.one_le_ncard_cliqueSizes_le hn G

example (n : ℕ) :
    SimpleGraph.cliqueSizes (⊤ : SimpleGraph (Fin n)) = {n} :=
  ErdosSwarm.Erdos775CliqueSizesBasic.cliqueSizes_top n

example : (SimpleGraph.cliqueSizes (⊤ : SimpleGraph (Fin 3))).ncard = 1 := by
  rw [ErdosSwarm.Erdos775CliqueSizesBasic.cliqueSizes_top]; simp
