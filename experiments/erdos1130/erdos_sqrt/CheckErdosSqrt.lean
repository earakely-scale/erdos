import ErdosSwarm

/-!
Fixture for Erdős #1130, `variants.erdos_sqrt` (Erdős 1947, Theorem 2): for `n ≥ 2` nodes
`-1 ≤ x₁ < ⋯ < xₙ ≤ 1`, `Υ(x) < √n`. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1130.erdos_1130.variants.erdos_sqrt :=
  ErdosSwarm.Results.erdos_1130_variants_erdos_sqrt

example : type_of% @_root_.Erdos1130.erdos_1130.variants.erdos_sqrt :=
  ErdosSwarm.Erdos1130.erdos_sqrt

open Erdos1129

namespace Erdos1130

-- the FC statement, token for token (FC 1130.lean:184-187, inside `namespace Erdos1130`,
-- under FC's `open Erdos1129`)
example (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : IsNodeSet x) :
    upsilon x < Real.sqrt n :=
  ErdosSwarm.Results.erdos_1130_variants_erdos_sqrt n hn x hx

end Erdos1130

open _root_.Erdos1130

-- the stronger form: some gap between two consecutive nodes has local maximum `< √n`
example (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : IsNodeSet x) :
    minInteriorGapMax x < Real.sqrt n :=
  ErdosSwarm.Erdos1130.minInteriorGapMax_lt_sqrt n hn x hx

lemma isNodeSet_std : IsNodeSet (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩ <;>
    fin_cases i <;> norm_num [Matrix.cons_val_two]

-- an instance: the nodes `-1, 0, 1` give `Υ < √3`
example : upsilon (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) < Real.sqrt 3 := by
  exact_mod_cast ErdosSwarm.Results.erdos_1130_variants_erdos_sqrt 3 (by norm_num) _ isNodeSet_std

-- the Lebesgue function is `1` at a node
example : lebesgueFunction (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) 0 = 1 := by
  simpa using ErdosSwarm.Erdos1130.lebesgueFunction_node isNodeSet_std.1.injective 1

/--
info: 'ErdosSwarm.Results.erdos_1130_variants_erdos_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1130_variants_erdos_sqrt
