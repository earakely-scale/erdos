import Mathlib
import FormalConjectures.ErdosProblems.«639»

/-!
# Erdős Problem 639 for `n ≤ 5`: every edge can be uncovered

Formal Conjectures' `Erdos639.uncoveredEdges C` (FC `639.lean`, line 71) is the set of edges of a
2-coloured `K_n` that lie in no monochromatic triangle. `Erdos639.erdos_639.variants.exact`
(FC `639.lean`, line 81) says that the largest number of such edges is
`if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4` [KeSu04, Theorem 1.1].
This file proves the `n ≤ 5` branch only, so it is a **partial result** of
`erdos_639.variants.exact` and has no `Results` entry.

* Upper bound (every `n`): an uncovered edge is off the diagonal, and `K_n` has `n.choose 2`
  such edges (`Sym2.card_subtype_not_diag`).
* Lower bound (`n ≤ 5`): colour `{x, y}` with `0` when `x` and `y` are neighbours on the 5-cycle
  `0 – 1 – 2 – 3 – 4 – 0` and with `1` otherwise. Both colour classes of `K_5` are 5-cycles, so
  no triangle is monochromatic and every edge is uncovered. After `interval_cases n`,
  `decide +kernel` checks the triangle-free condition over all `x y z : Fin n`.
-/

open Erdos639

namespace ErdosSwarm.Erdos639

/-- `K_n` has `n.choose 2` edges: the off-diagonal elements of `Sym2 (Fin n)`. -/
theorem ncard_not_isDiag (n : ℕ) : {e : Sym2 (Fin n) | ¬e.IsDiag}.ncard = n.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Fintype.card_subtype,
    Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Every 2-colouring of `K_n` has at most `n.choose 2` uncovered edges. -/
theorem uncoveredEdges_ncard_le_choose {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    (uncoveredEdges C).ncard ≤ n.choose 2 :=
  ncard_not_isDiag n ▸ Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _)

/-- `a` and `b` are neighbours on the 5-cycle `0 – 1 – 2 – 3 – 4 – 0`. -/
def cycAdj (a b : ℕ) : Prop := (a + 1) % 5 = b ∨ (b + 1) % 5 = a

instance (a b : ℕ) : Decidable (cycAdj a b) := by unfold cycAdj; infer_instance

theorem cycAdj_comm (a b : ℕ) : cycAdj a b ↔ cycAdj b a := or_comm

/-- The 5-cycle colouring of `K_n`: colour `0` on the 5-cycle edges, `1` on the others. -/
def cycleColouring (n : ℕ) : Sym2 (Fin n) → Fin 2 :=
  Sym2.lift ⟨fun x y => if cycAdj x.val y.val then 0 else 1, fun x y => by
    simp only [cycAdj_comm x.val y.val]⟩

@[simp] theorem cycleColouring_mk {n : ℕ} (x y : Fin n) :
    cycleColouring n s(x, y) = if cycAdj x.val y.val then 0 else 1 := rfl

/-- For `n ≤ 5`, the 5-cycle colouring of `K_n` has no monochromatic triangle. -/
theorem cycleColouring_no_mono {n : ℕ} (hn : n ≤ 5) :
    ∀ x y z : Fin n, x ≠ y → z ≠ x → z ≠ y →
      ¬(cycleColouring n s(x, z) = cycleColouring n s(x, y) ∧
        cycleColouring n s(y, z) = cycleColouring n s(x, y)) := by
  interval_cases n <;> decide +kernel

/-- For `n ≤ 5`, every edge of the 5-cycle colouring of `K_n` is uncovered. -/
theorem uncoveredEdges_cycleColouring {n : ℕ} (hn : n ≤ 5) :
    uncoveredEdges (cycleColouring n) = {e : Sym2 (Fin n) | ¬e.IsDiag} := by
  ext e
  refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
  rintro x y rfl ⟨z, hzx, hzy, h1, h2⟩
  exact cycleColouring_no_mono hn x y z (Sym2.mk_isDiag_iff.not.mp he) hzx hzy ⟨h1, h2⟩

/-- For `n ≤ 5`, some 2-colouring of `K_n` leaves all `n.choose 2` edges uncovered. -/
theorem exists_uncoveredEdges_ncard_eq_choose {n : ℕ} (hn : n ≤ 5) :
    ∃ C : Sym2 (Fin n) → Fin 2, (uncoveredEdges C).ncard = n.choose 2 :=
  ⟨cycleColouring n, by rw [uncoveredEdges_cycleColouring hn, ncard_not_isDiag]⟩

/-- The `n ≤ 5` branch of FC's `erdos_639.variants.exact`: the maximum number of uncovered
edges over all 2-colourings of `K_n` is `n.choose 2`. -/
theorem isGreatest_uncoveredEdges_of_le_five {n : ℕ} (hn : n ≤ 5) :
    IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard)
      (n.choose 2) := by
  obtain ⟨C, hC⟩ := exists_uncoveredEdges_ncard_eq_choose hn
  exact ⟨⟨C, hC⟩, by rintro _ ⟨C', rfl⟩; exact uncoveredEdges_ncard_le_choose C'⟩

end ErdosSwarm.Erdos639
