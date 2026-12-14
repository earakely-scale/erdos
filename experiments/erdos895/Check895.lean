import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos895`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos895/Check895.lean`

FC `895.lean`, lines 45 (`erdos_895`) and 57 (`erdos_895.variants.eighteen`), restated token for
token and checked against `type_of%` by `rfl`; the Results exports; the CNF's shape; the sharpness
graph for `n = 17`; and the axioms, pinned.
-/

open Filter

namespace Erdos895

example : (type_of% @Erdos895.erdos_895) =
    ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a b c : Set.Icc 1 n, a ≠ b ∧ (a : ℕ) + (b : ℕ) = c ∧ G.IsIndepSet {a, b, c} := rfl

set_option linter.unusedVariables false in
example : (type_of% @Erdos895.erdos_895.variants.eighteen) =
    ∀ (n : ℕ) (hn : 18 ≤ n) (G : SimpleGraph (Set.Icc 1 n)) (hG : G.CliqueFree 3),
    ∃ a b c : Set.Icc 1 n, a ≠ b ∧ (a : ℕ) + (b : ℕ) = c ∧ G.IsIndepSet {a, b, c} := rfl

example : type_of% @Erdos895.erdos_895 := ErdosSwarm.Results.erdos_895

example : type_of% @Erdos895.erdos_895.variants.eighteen :=
  ErdosSwarm.Results.erdos_895_variants_eighteen

-- The case `n = 18` itself.
example (G : SimpleGraph (Set.Icc 1 18)) (hG : G.CliqueFree 3) :
    ∃ a b c : Set.Icc 1 18, a ≠ b ∧ (a : ℕ) + (b : ℕ) = c ∧ G.IsIndepSet {a, b, c} :=
  ErdosSwarm.Erdos895.eighteen 18 le_rfl G hG

-- `n = 17` fails, so `18` is sharp.
example : ¬ ∀ G : SimpleGraph (Set.Icc 1 17), G.CliqueFree 3 →
    ∃ a b c : Set.Icc 1 17, a ≠ b ∧ (a : ℕ) + (b : ℕ) = c ∧ G.IsIndepSet {a, b, c} :=
  ErdosSwarm.Erdos895.not_seventeen

end Erdos895

namespace ErdosSwarm.Erdos895

-- `F18`: `C(18, 3) = 816` triangle clauses and `∑_{a ≤ 8} (18 - 2a) = 72` Schur clauses, as in
-- the header `p cnf 324 888` of `sat18.cnf`.
example : triClauses.length = 816 ∧ schurClauses.length = 72 ∧ F18.length = 888 := by
  decide +kernel

-- The first clause of each kind: the triangle `{1, 2, 3}` and the triple `{1, 2, 3}`.
example : triClauses.head? = some [.neg (idx 1 2), .neg (idx 1 3), .neg (idx 2 3)] := rfl

example : schurClauses.head? = some [.pos (idx 1 2), .pos (idx 1 3), .pos (idx 2 3)] := rfl

-- The `n = 17` graph has 42 edges, and `{1, 2, 3}` meets the edge `{1, 3}`.
example : edges17.length = 42 ∧ adj17 3 1 = true ∧ adj17 1 2 = false := by decide

/-- info: 'ErdosSwarm.Erdos895.eighteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eighteen

/-- info: 'ErdosSwarm.Erdos895.erdos_895' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_895

/-- info: 'ErdosSwarm.Erdos895.not_seventeen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_seventeen

/-- info: 'ErdosSwarm.Erdos895.F18_unsat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms F18_unsat

end ErdosSwarm.Erdos895
