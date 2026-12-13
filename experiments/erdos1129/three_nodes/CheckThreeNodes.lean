import ErdosSwarm

/-!
Fixture for Erdős #1129, `variants.three_nodes` (Bernstein): `-1, 0, 1` is the only canonical
three-node set whose Lebesgue constant is minimal among all node sets in `[-1, 1]`, and that
constant is `5/4`. Run from the repository root with `lake env lean -DwarningAsError=true` on this
file.
-/

open ErdosSwarm.Erdos1129

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1129.erdos_1129.variants.three_nodes :=
  ErdosSwarm.Results.erdos_1129_variants_three_nodes

example : type_of% @_root_.Erdos1129.erdos_1129.variants.three_nodes :=
  ErdosSwarm.Erdos1129.three_nodes

namespace Erdos1129

-- the FC statement, token for token (FC 1129.lean:207-210, inside `namespace Erdos1129`)
example :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 :=
  ErdosSwarm.Results.erdos_1129_variants_three_nodes

end Erdos1129

open _root_.Erdos1129

-- every three-node set has `Λ ≥ 5/4`, and `Λ ≤ 5/4` forces equal gaps
example {x : Fin 3 → ℝ} (hx : IsNodeSet x) : 5 / 4 ≤ lebesgueConstant x := five_quarters_le hx
example {x : Fin 3 → ℝ} (hx : IsNodeSet x) (h : lebesgueConstant x ≤ 5 / 4) :
    x 1 - x 0 = x 2 - x 1 :=
  gaps_eq_of_le hx h

-- an instance: the canonical nodes `-1, 1/2, 1` have unequal gaps, so `Λ > 5/4`
example : 5 / 4 < lebesgueConstant (![(-1 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) := by
  have hx : IsNodeSet (![(-1 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) := by
    refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩ <;>
      fin_cases i <;> norm_num [Matrix.cons_val_two]
  by_contra h
  have := gaps_eq_of_le hx (not_lt.1 h)
  norm_num [Matrix.cons_val_two] at this

-- on `[0, 1]` the Lebesgue function of `-1, 0, 1` is `1 + t - t²`, maximal at `t = 1/2`
example : lebesgueFunction std (1 / 2) = 5 / 4 := by
  rw [lebesgueFunction_std]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/--
info: 'ErdosSwarm.Results.erdos_1129_variants_three_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1129_variants_three_nodes
