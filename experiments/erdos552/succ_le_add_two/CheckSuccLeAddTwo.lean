import ErdosSwarm

/-!
Fixture for Erdős #552, `variants.succ_le_add_two` (Chen 1997): `R(C₄, S_{n+1}) ≤ R(C₄, S_n) + 2`
for `n ≥ 1`. Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos552.erdos_552.variants.succ_le_add_two :=
  ErdosSwarm.Results.erdos_552_variants_succ_le_add_two

example : type_of% @_root_.Erdos552.erdos_552.variants.succ_le_add_two :=
  ErdosSwarm.Erdos552.succ_le_add_two

namespace Erdos552

-- the FC statement, token for token (FC 552.lean:75-79, inside `namespace Erdos552`; no opens)
example (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (n + 1))) ≤
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) + 2 :=
  ErdosSwarm.Results.erdos_552_variants_succ_le_add_two n hn

end Erdos552

open SimpleGraph ErdosSwarm.Erdos552

-- the first instance, `R(C₄, S₂) ≤ R(C₄, S₁) + 2`
example : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 2)) ≤
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 1)) + 2 :=
  succ_le_add_two 1 le_rfl

-- a star `K_{1,k}` sits in `H` iff some vertex has degree `≥ k`: `K_{1,3}` is in `K₄`, `K_{1,4}` is not
example : completeBipartiteGraph (Fin 1) (Fin 3) ⊑ (⊤ : SimpleGraph (Fin 4)) :=
  (star_le_iff_degree _ 3).2 ⟨0, by simp⟩
example : ¬ completeBipartiteGraph (Fin 1) (Fin 4) ⊑ (⊤ : SimpleGraph (Fin 4)) := by
  rw [star_le_iff_degree]
  rintro ⟨v, hv⟩
  simp at hv

-- Chen's step on the sets: `m ∈ S n → m + 2 ∈ S (n + 1)` for `n ≥ 1`, and `S (n + 1) ⊆ S n`
example {m : ℕ} (hm : m ∈ S 1) : m + 2 ∈ S 2 := mem_succ le_rfl hm
example : S 3 ⊆ S 2 := S_succ_subset 2

-- the regular case of the friendship theorem: no `3`-regular graph has exactly one common
-- neighbour for every pair (here on `Fin 7`, the only order allowed by `N - 1 = d (d - 1)`)
example (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hf : ∀ u w, u ≠ w → Finset.card (ErdosSwarm.Erdos556.common G u w) = 1) : False :=
  not_regular_friendship le_rfl hreg hf (by simp)

/--
info: 'ErdosSwarm.Results.erdos_552_variants_succ_le_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_552_variants_succ_le_add_two
