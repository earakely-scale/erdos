import ErdosSwarm

/-!
Fixture for Erdős #640, `k = 3` (`ErdosSwarm/Erdos640Three.lean`), checked through the root
import. It restates FC `Erdos640.erdos_640.variants.three` via `type_of%` and written out as in
pinned `640.lean`, then instantiates it on `K₃`, `C₅` and `C₇`.
-/

open SimpleGraph

/-- The Results export is the FC statement, verbatim. -/
example : type_of% @_root_.Erdos640.erdos_640.variants.three :=
  ErdosSwarm.Results.erdos_640_variants_three

namespace Erdos640

/-- The statement written out token for token as in pinned `640.lean`. -/
example (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : (3 : ℕ∞) ≤ G.chromaticNumber) : HasHighChromaticOddCycle G 3 :=
  ErdosSwarm.Results.erdos_640_variants_three n G hG

end Erdos640

/-- `K₃` has chromatic number 3, so it has an odd cycle inducing chromatic number ≥ 3. -/
example : Erdos640.HasHighChromaticOddCycle (⊤ : SimpleGraph (Fin 3)) 3 :=
  ErdosSwarm.Erdos640.three 3 ⊤ (by rw [chromaticNumber_top]; simp)

/-- The 5-cycle. -/
example : Erdos640.HasHighChromaticOddCycle (cycleGraph 5) 3 :=
  ErdosSwarm.Erdos640.three 5 _ (by rw [chromaticNumber_cycleGraph_of_odd 5 (by norm_num) ⟨2, rfl⟩])

/-- The general form holds for graphs on any vertex type, e.g. on `ℤ` with a triangle. -/
example (G : SimpleGraph ℤ) (h : 3 ≤ G.chromaticNumber) : Erdos640.HasHighChromaticOddCycle G 3 :=
  ErdosSwarm.Erdos640.hasHighChromaticOddCycle_three G h

/-- The key lemma: the closed walk going round `C₇` once (length 7) yields an odd cycle. -/
example : ∃ (v : Fin 7) (c : (cycleGraph 7).Walk v v), c.IsCycle ∧ Odd c.length :=
  ErdosSwarm.Erdos640.exists_odd_cycle_of_odd_loop 7 (cycleGraph.cycle 4)
    cycleGraph.length_cycle ⟨3, rfl⟩

/-- Going three times round the triangle is a closed walk of odd length 9 that is not a cycle;
it still yields an odd cycle. -/
example : ∃ (v : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk v v), c.IsCycle ∧ Odd c.length := by
  let t : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
  exact ErdosSwarm.Erdos640.exists_odd_cycle_of_odd_loop 9 ((t.append t).append t) (by simp [t])
    ⟨4, rfl⟩

#print axioms ErdosSwarm.Results.erdos_640_variants_three
#print axioms ErdosSwarm.Erdos640.exists_odd_cycle_of_odd_loop
