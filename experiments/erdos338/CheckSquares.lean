import ErdosSwarm

/-!
# Check: Erdős #338, the squares have basis order exactly 4

This is the first conjunct of FC `erdos_338.variants.squares` (338.lean:328). The second
conjunct (restricted order `5`, Pall 1933) is not proved, so there is no Results entry.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos338/CheckSquares.lean`
-/

open Erdos338

-- The main statement, restated.
example : basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4 := ErdosSwarm.Erdos338.basisOrder_sq

-- The two halves.
example : HasOrder (Set.range fun k : ℕ ↦ k ^ 2) 4 := ErdosSwarm.Erdos338.hasOrder_sq_four
example : ¬ HasOrder (Set.range fun k : ℕ ↦ k ^ 2) 3 := ErdosSwarm.Erdos338.not_hasOrder_sq_three

-- So the order is not `3` and is at most `4`.
example : basisOrder (Set.range fun k : ℕ ↦ k ^ 2) ≠ 3 := by
  rw [ErdosSwarm.Erdos338.basisOrder_sq]; decide
example : basisOrder (Set.range fun k : ℕ ↦ k ^ 2) ≤ 4 :=
  (ErdosSwarm.Erdos338.basisOrder_sq).le

-- The obstruction: `7 = 4 + 1 + 1 + 1` needs four squares, and no three squares sum to
-- `8 · 10 + 7 = 87` (a direct kernel check over `a ≤ b ≤ c ≤ 9`).
example : (7 : ℕ) = 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 := by norm_num
example : ∀ a < 10, ∀ b < 10, ∀ c < 10, a ^ 2 + b ^ 2 + c ^ 2 ≠ 87 := by decide
example : ({2 ^ 2, 1 ^ 2, 1 ^ 2} : Multiset ℕ).sum % 8 ≠ 7 :=
  ErdosSwarm.Erdos338.sum_mod_eight_ne_seven _ (by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩) (by simp)

/--
info: 'ErdosSwarm.Erdos338.hasOrder_sq_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos338.hasOrder_sq_four

/--
info: 'ErdosSwarm.Erdos338.not_hasOrder_sq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos338.not_hasOrder_sq_three

/--
info: 'ErdosSwarm.Erdos338.basisOrder_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos338.basisOrder_sq
