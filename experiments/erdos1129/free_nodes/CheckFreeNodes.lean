import ErdosSwarm

/-!
Fixture for Erdős #1129, `variants.free_nodes_not_unique` ([RaVa15, Theorem 2.5]): for `n ≥ 3`,
the node sets in `[-1, 1]` with minimal Lebesgue constant form an uncountable set. Run from the
repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos1129

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1129.erdos_1129.variants.free_nodes_not_unique :=
  ErdosSwarm.Results.erdos_1129_variants_free_nodes_not_unique

example : type_of% @_root_.Erdos1129.erdos_1129.variants.free_nodes_not_unique :=
  ErdosSwarm.Erdos1129.free_nodes_not_unique

namespace Erdos1129

-- the FC statement, token for token (FC 1129.lean:198-199, inside `namespace Erdos1129`)
example (n : ℕ) (hn : 3 ≤ n) :
    ¬ {x : Fin n → ℝ | IsMinimiser x}.Countable :=
  ErdosSwarm.Results.erdos_1129_variants_free_nodes_not_unique n hn

end Erdos1129

open _root_.Erdos1129

-- a minimiser exists for every `n ≥ 2`, and one of them is canonical
example : ∃ x : Fin 4 → ℝ, IsMinimiser x := exists_isMinimiser (by norm_num)
example : ∃ x : Fin 5 → ℝ, IsMinimiser x := exists_isMinimiser (by norm_num)
example : ∃ x : Fin 4 → ℝ, IsCanonical x ∧ IsMinimiser x := exists_canonical_minimiser (by norm_num)

-- for `n ≥ 3` every node set has `Λ > 1 = L(±1)`; e.g. `Λ(-1, 0, 1) = 5/4`
example {x : Fin 3 → ℝ} (hx : IsNodeSet x) : 1 < lebesgueConstant x :=
  one_lt_lebesgueConstant le_rfl hx
example : 1 < lebesgueConstant std := by rw [lebesgueConstant_std]; norm_num

-- the Lebesgue function is affine invariant
example (x : Fin 3 → ℝ) (t : ℝ) :
    lebesgueFunction (fun i => 2 * x i + 1) (2 * t + 1) = lebesgueFunction x t :=
  lebesgueFunction_affine x two_ne_zero 1 t

-- contrast with `variants.three_nodes`: one canonical minimiser, but infinitely many minimisers
example : {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = {std} :=
  three_nodes.1
example : {x : Fin 3 → ℝ | IsMinimiser x}.Infinite :=
  fun h => free_nodes_not_unique 3 le_rfl h.countable

/--
info: 'ErdosSwarm.Results.erdos_1129_variants_free_nodes_not_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1129_variants_free_nodes_not_unique
