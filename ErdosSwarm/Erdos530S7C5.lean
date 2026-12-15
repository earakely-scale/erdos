import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# A five-cycle counterexample to the split bound for Erdős #530

Take `I = ∅`. For each of the 32 vertex subsets of the five-cycle, count the vertices
pivotal for both that subset and its complement. The priority rule below gives a total
of 68, so the split average is 17/8 and exceeds the proposed bound of 2.
See `experiments/erdos530/upper-marginal-sharp/alpha2/S7.md` §0 for the split bound
and `experiments/erdos530/upper-marginal-sharp/alpha2/NOTES.md` §4 for the five-cycle example.
-/

namespace ErdosSwarm.Erdos530S7C5

/-- The five cycle edges in priority order. -/
def edges : List (Finset (Fin 5)) :=
  [{0, 1}, {1, 2}, {2, 3}, {4, 0}, {3, 4}]

/-- Choose the first edge in `Y`, or its least vertex if it contains no edge. Return ∅ on ∅. -/
def f (Y : Finset (Fin 5)) : Finset (Fin 5) :=
  match edges.find? (fun e => decide (e ⊆ Y)) with
  | some e => e
  | none =>
    match (List.finRange 5).find? (fun v => decide (v ∈ Y)) with
    | some v => {v}
    | none => ∅

/-- Vertices chosen by the rule when inserted into `Y`. -/
def pv (Y : Finset (Fin 5)) : Finset (Fin 5) :=
  Finset.univ.filter fun v => v ∈ f (insert v Y)

/-- Summing the common pivotal vertices over the 32 splits gives 68. -/
theorem split_sum_eq : ∑ S : Finset (Fin 5), (pv S ∩ pv Sᶜ).card = 68 := by
  decide +kernel

/-- This five-cycle priority rule exceeds the proposed split bound. -/
theorem s7_fails_on_C5 : 2 * 2 ^ 5 < ∑ S : Finset (Fin 5), (pv S ∩ pv Sᶜ).card := by
  rw [split_sum_eq]
  decide

end ErdosSwarm.Erdos530S7C5
