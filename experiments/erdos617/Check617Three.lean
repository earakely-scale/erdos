import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos617Three`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos617/Check617Three.lean`

FC `617.lean`, line 53 (`erdos_617.variants.r_eq_3`), restated token for token and checked against
`type_of%` by `rfl`; the Results export; the sharpness colouring of `K₉` as a member of the set in
FC's `erdos_617.variants.r2` (line 76) at `r = 3`; the CNF's shape; and the axioms, pinned.
-/

namespace Erdos617

set_option linter.unusedVariables false in
example : (type_of% @Erdos617.erdos_617.variants.r_eq_3) =
    ∀ (r : ℕ) (hr : r ≥ 3) {V : Type} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3^2 + 1) (coloring : Sym2 V → Fin 3),
    ∃ (S : Finset V) (k : Fin 3),
      S.card = 3 + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := rfl

example : type_of% @Erdos617.erdos_617.variants.r_eq_3 :=
  ErdosSwarm.Results.erdos_617_variants_r_eq_3

-- The case `V = Fin 10` itself.
example (coloring : Sym2 (Fin 10) → Fin 3) :
    ∃ (S : Finset (Fin 10)) (k : Fin 3), S.card = 4 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k :=
  ErdosSwarm.Erdos617.Three.r_eq_3 3 le_rfl (by simp) coloring

-- `r = 3` lies in the set of FC's `erdos_617.variants.r2` (its text, token for token): `K₉` has a
-- balanced `3`-colouring, so `3 ^ 2 + 1` is sharp.
example : 3 ∈ {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k} :=
  ErdosSwarm.Erdos617.Three.not_nine

end Erdos617

namespace ErdosSwarm.Erdos617.Three

-- `F`: `45` ALO, `3 · 45 = 135` AMO, `3 · C(10, 4) = 630` balance and `3 · 8 = 24` star clauses,
-- as in the header `p cnf 300 834` of `r3.cnf`.
example : aloClauses.length = 45 ∧ amoClauses.length = 135 ∧ balClauses.length = 630 ∧
    monoClauses.length = 24 ∧ F.length = 834 := by
  decide +kernel

-- The first balance clause: colour `0` on the `4`-set `{0, 1, 2, 3}`.
example : balClauses.head? = some [.pos (var 0 1 0), .pos (var 0 2 0), .pos (var 0 3 0),
    .pos (var 1 2 0), .pos (var 1 3 0), .pos (var 2 3 0)] := rfl

-- The first star clause: not `colour(0, 1) = 1` and `colour(0, 2) = 0`.
example : monoClauses.head? = some [.neg (var 0 1 1), .neg (var 0 2 0)] := rfl

-- `col9` has a zero diagonal (`col9_symm` is its symmetry).
example : ∀ a, col9 a a = 0 := by decide

/-- info: 'ErdosSwarm.Erdos617.Three.r_eq_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r_eq_3

/-- info: 'ErdosSwarm.Erdos617.Three.not_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_nine

/-- info: 'ErdosSwarm.Erdos617.Three.F_unsat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms F_unsat

end ErdosSwarm.Erdos617.Three
