import ErdosSwarm.Erdos629ErtLower

/-!
# The first value and monotonicity of the Erdős #629 function

The single edge witnesses the upper bound on `n 1`. A graph witnessing `n l`
also witnesses the upper bound `n k ≤ n l` whenever `k ≤ l`.
-/

namespace ErdosSwarm.Erdos629NOne

open _root_.Erdos629 ErdosSwarm.Erdos629

/-- Giving both ends of the single edge the same singleton list prevents a proper colouring. -/
theorem not_isKChoosable_one_top : ¬ (⊤ : SimpleGraph (Fin 2)).IsKChoosable 1 := by
  intro h
  obtain ⟨C, hC⟩ := h (fun _ => {0}) (fun _ => Finset.card_singleton 0)
  have hzero (v : Fin 2) : C v = 0 := Finset.mem_singleton.mp (hC v)
  exact C.valid (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
    ((hzero 0).trans (hzero 1).symm)

/-- The least order of a bipartite graph with list chromatic number greater than one is two. -/
theorem n_one_eq : n 1 = 2 := by
  apply le_antisymm
  · apply n_le (⊤ : SimpleGraph (Fin 2))
    · simpa using (⊤ : SimpleGraph (Fin 2)).colorable_of_fintype
    · exact lt_listChromaticNumber_of_not_isKChoosable not_isKChoosable_one_top
  · have h : 1 < n 1 := by simpa using two_pow_lt_n (k := 1) le_rfl
    exact Nat.succ_le_of_lt h

/-- Increasing the list-size threshold weakly increases the least order of a witness. -/
theorem monotone_n : Monotone n := by
  intro k l hkl
  obtain ⟨G, hG, hl⟩ := n_mem l
  exact n_le G hG (lt_of_le_of_lt hkl hl)

end ErdosSwarm.Erdos629NOne
