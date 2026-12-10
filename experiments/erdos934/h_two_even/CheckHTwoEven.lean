import ErdosSwarm

/-!
# Check: Erdős #934, the lower half of the even case of `erdos_934.variants.h_two`

FC states `4 h₂(d) ≤ 5 d² + 4` for all `d`, with equality for even `d`. This checks the lower
bound `5 d² + 4 ≤ 4 h₂(d)` for even `d`, from the blown-up 5-cycle
`ErdosSwarm.Erdos934.blowC5 m` (`5 m` vertices, `5 m²` edges, every degree `2 m`). The upper bound
is not proved, so nothing is added to `Results.lean`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos934/h_two_even/CheckHTwoEven.lean`
-/

section Literal

open Erdos934

-- The FC statement, token for token as in FC 934.lean (not proved here).
example : Prop :=
    (∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) ∧
      ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4

-- The two theorems.
example (m : ℕ) : 5 * m ^ 2 + 1 ≤ h 2 (2 * m) := ErdosSwarm.Erdos934.h_two_ge m
example (d : ℕ) : Even d → 5 * d ^ 2 + 4 ≤ 4 * h 2 d :=
  ErdosSwarm.Erdos934.four_mul_h_two_ge_of_even

-- With the lower half, FC's upper bound for all `d` gives FC's even equality.
example (hup : ∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) :
    ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4 :=
  fun d hd => le_antisymm (hup d) (ErdosSwarm.Erdos934.four_mul_h_two_ge_of_even hd)

-- The bound at `d = 0, 2, 4`.
example : 1 ≤ h 2 0 := by simpa using ErdosSwarm.Erdos934.h_two_ge 0
example : 6 ≤ h 2 2 := by simpa using ErdosSwarm.Erdos934.h_two_ge 1
example : 21 ≤ h 2 4 := by simpa using ErdosSwarm.Erdos934.h_two_ge 2
example : 5 * 4 ^ 2 + 4 ≤ 4 * h 2 4 :=
  ErdosSwarm.Erdos934.four_mul_h_two_ge_of_even ⟨2, rfl⟩

-- With the accepted edge-growth bound `h t d ≤ 2 ∑_{j ≤ t} (d - 1) ^ j`, `21 ≤ h 2 4 ≤ 26`.
example : 21 ≤ h 2 4 ∧ h 2 4 ≤ 26 :=
  ⟨by simpa using ErdosSwarm.Erdos934.h_two_ge 2,
    by simpa [Finset.sum_range_succ] using
      ErdosSwarm.Erdos934.h_le_two_mul_geom_sum 2 4 (by decide)⟩

-- The `m = 2` witness: `20` edges, every degree `4`, no two edges at distance `≥ 2`.
example : (ErdosSwarm.Erdos934.blowC5 2).edgeSet.ncard = 20 := by
  simpa using ErdosSwarm.Erdos934.blowC5_ncard_edgeSet 2
example (v : Fin (5 * 2)) : ((ErdosSwarm.Erdos934.blowC5 2).neighborSet v).ncard = 4 := by
  simpa using ErdosSwarm.Erdos934.blowC5_ncard_neighborSet 2 v
example : ¬ HasFarEdges (ErdosSwarm.Erdos934.blowC5 2) 2 :=
  ErdosSwarm.Erdos934.blowC5_not_hasFarEdges 2

-- Spot checks: vertex `i` of `Fin 10` lies in class `i / 2`.
example : ErdosSwarm.Erdos934.blowC5Class 2 7 = 3 := by decide
example : (ErdosSwarm.Erdos934.blowC5 2).Adj 0 2 := by decide
example : (ErdosSwarm.Erdos934.blowC5 2).Adj 1 9 := by decide
example : ¬ (ErdosSwarm.Erdos934.blowC5 2).Adj 0 1 := by decide
example : ¬ (ErdosSwarm.Erdos934.blowC5 2).Adj 0 4 := by decide
-- Direct counts, independent of the general lemmas.
example : (Finset.univ.filter fun w => (ErdosSwarm.Erdos934.blowC5 2).Adj 0 w).card = 4 := by
  decide
example : (Finset.univ.filter fun p : Fin (5 * 2) × Fin (5 * 2) =>
    p.1 < p.2 ∧ (ErdosSwarm.Erdos934.blowC5 2).Adj p.1 p.2).card = 20 := by
  decide

end Literal

/-- info: 'ErdosSwarm.Erdos934.h_two_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_two_ge

/--
info: 'ErdosSwarm.Erdos934.four_mul_h_two_ge_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.four_mul_h_two_ge_of_even
