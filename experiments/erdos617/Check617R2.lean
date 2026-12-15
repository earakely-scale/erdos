import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos617R2`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos617/Check617R2.lean`

FC `617.lean`, line 76 (`erdos_617.variants.r2`), restated token for token and checked against
`type_of%` by `rfl`; the Results export; small cases of the slope colouring; and the axioms,
pinned.
-/

namespace Erdos617

example : (type_of% @Erdos617.erdos_617.variants.r2) =
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite := rfl

example : type_of% @Erdos617.erdos_617.variants.r2 :=
  ErdosSwarm.Results.erdos_617_variants_r2

-- `r = 5` and `r = 7` are in FC's set (its text, token for token).
example : 5 ∈ {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k} :=
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  ErdosSwarm.Erdos617.R2.mem 5

example : 7 ∈ {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k} :=
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  ErdosSwarm.Erdos617.R2.mem 7

end Erdos617

namespace ErdosSwarm.Erdos617.R2

-- At `p = 5`: the slope of `(0, 0)–(2, 1)` is `1 / 2 = 3`, it is symmetric, and vertical pairs
-- get `0`.
example : haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    slope 5 (0, 0) (2, 1) = 3 ∧ slope 5 (2, 1) (0, 0) = 3 ∧ slope 5 (1, 0) (1, 4) = 0 := by
  decide +kernel

-- At `p = 3` every one of the `C(9, 4) = 126` four-point sets sees all `3` slopes, checked
-- directly by `decide`.
example : haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    ∀ S ∈ (Finset.univ : Finset (ZMod 3 × ZMod 3)).powersetCard 4, ∀ k : ZMod 3,
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ slope 3 u v = k := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos617.R2.r2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r2

/-- info: 'ErdosSwarm.Erdos617.R2.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem

end ErdosSwarm.Erdos617.R2
