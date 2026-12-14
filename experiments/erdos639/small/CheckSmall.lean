import ErdosSwarm

/-! # Checking the `n ≤ 5` case of Erdős Problem 639

`ErdosSwarm.Erdos639Small` proves the `n ≤ 5` branch of FC's `erdos_639.variants.exact`
(FC `639.lean`, line 81) only: a partial result. This fixture restates the three module theorems,
derives the `n = 5` instance (maximum `10`) and FC's `if` value for `n ≤ 5`, and pins the axioms. -/

namespace ErdosSwarm.Erdos639

/- ## The three module theorems, restated -/

example {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    (_root_.Erdos639.uncoveredEdges C).ncard ≤ n.choose 2 :=
  uncoveredEdges_ncard_le_choose C

example {n : ℕ} (hn : n ≤ 5) :
    ∃ C : Sym2 (Fin n) → Fin 2, (_root_.Erdos639.uncoveredEdges C).ncard = n.choose 2 :=
  exists_uncoveredEdges_ncard_eq_choose hn

example {n : ℕ} (hn : n ≤ 5) :
    IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (_root_.Erdos639.uncoveredEdges C).ncard)
      (n.choose 2) :=
  isGreatest_uncoveredEdges_of_le_five hn

/- ## The instance `n = 5` -/

/-- Over all 2-colourings of `K_5`, the maximum number of uncovered edges is `10`. -/
example : IsGreatest
    (Set.range fun C : Sym2 (Fin 5) → Fin 2 => (_root_.Erdos639.uncoveredEdges C).ncard) 10 :=
  isGreatest_uncoveredEdges_of_le_five (n := 5) le_rfl

/- ## FC's `if` value for `n ≤ 5` -/

/-- For `n ≤ 5`, the value in FC's `erdos_639.variants.exact` is the maximum. -/
example (n : ℕ) (hn : n ≤ 5) :
    IsGreatest
      (Set.range fun C : Sym2 (Fin n) → Fin 2 => (_root_.Erdos639.uncoveredEdges C).ncard)
      (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4) := by
  rw [if_pos hn]
  exact isGreatest_uncoveredEdges_of_le_five hn

end ErdosSwarm.Erdos639

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos639.isGreatest_uncoveredEdges_of_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos639.isGreatest_uncoveredEdges_of_le_five
