import ErdosSwarm

/-! # Root-import checks for `Erdos358.f_id` (Erdős problem 358, textbook fact) -/

/-- The Results theorem has exactly the pinned FC type. -/
example : type_of% @_root_.Erdos358.f_id :=
  ErdosSwarm.Results.erdos_358_f_id

namespace Erdos358

open Filter Finset

/-- Token for token with pinned `FormalConjectures/ErdosProblems/358.lean`, line 66. -/
example : f id = fun n ↦ #{d ∈ n.divisors | Odd d} :=
  ErdosSwarm.Results.erdos_358_f_id

end Erdos358

/-- `15 = 15 = 7 + 8 = 4 + 5 + 6 = 1 + 2 + 3 + 4 + 5`: four representations, one per odd divisor
`1, 3, 5, 15`. -/
example : Erdos358.f id 15 = 4 := by
  rw [ErdosSwarm.Results.erdos_358_f_id]
  decide

/-- `16 = 16` is the only representation; `1` is the only odd divisor of `16`. -/
example : Erdos358.f id 16 = 1 := by
  rw [ErdosSwarm.Results.erdos_358_f_id]
  decide

/-- The four representations of `15` are in the set that `f` counts. -/
example : (15, 15) ∈ Erdos358.intervalRepresentations id 15 ∧
    (7, 8) ∈ Erdos358.intervalRepresentations id 15 ∧
    (4, 6) ∈ Erdos358.intervalRepresentations id 15 ∧
    (1, 5) ∈ Erdos358.intervalRepresentations id 15 := by
  refine ⟨⟨by norm_num, by norm_num, by decide⟩, ⟨by norm_num, by norm_num, by decide⟩,
    ⟨by norm_num, by norm_num, by decide⟩, ⟨by norm_num, by norm_num, by decide⟩⟩

/-- For `n = 0` both sides are `0`: the representation set is infinite. -/
example : Erdos358.f id 0 = 0 := by
  rw [ErdosSwarm.Results.erdos_358_f_id]
  decide

#print axioms ErdosSwarm.Erdos358.f_id_eq_card_odd_divisors
#print axioms ErdosSwarm.Results.erdos_358_f_id
