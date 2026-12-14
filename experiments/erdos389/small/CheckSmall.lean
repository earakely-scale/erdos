import ErdosSwarm

/-!
Fixture for `ErdosSwarm/Erdos389Small.lean`: Erdős #389 for `n ≤ 11`. It restates FC's
`erdos_389` (`FormalConjectures/ErdosProblems/389.lean:37`) token for token with `n ≤ 11` added,
and FC's `erdos_389.variants.mehta_four` (`389.lean:46`) token for token. It also restates the
least `k` for each `n ≤ 11` with FC's set written out, checks two small instances, and pins the
axioms.
-/

namespace Erdos389

/-- FC's `erdos_389`, token for token, with `n ≤ 11` added. -/
example :
    ∀ n ≥ 1, n ≤ 11 → ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) :=
  ErdosSwarm.Erdos389Small.erdos_389_of_le_eleven

/-- FC's `erdos_389.variants.mehta_four`, token for token. -/
example :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) }
      207 :=
  ErdosSwarm.Erdos389Small.mehta_four

end Erdos389

namespace ErdosSwarm.Erdos389Small

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (1 + i) ∣ ∏ i ∈ Finset.range k, (1 + k + i) } 1 :=
  isLeast_one

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (2 + i) ∣ ∏ i ∈ Finset.range k, (2 + k + i) } 5 :=
  isLeast_two

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (3 + i) ∣ ∏ i ∈ Finset.range k, (3 + k + i) } 4 :=
  isLeast_three

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) } 207 :=
  isLeast_four

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (5 + i) ∣ ∏ i ∈ Finset.range k, (5 + k + i) } 206 :=
  isLeast_five

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (6 + i) ∣ ∏ i ∈ Finset.range k, (6 + k + i) } 2475 :=
  isLeast_six

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (7 + i) ∣ ∏ i ∈ Finset.range k, (7 + k + i) } 984 :=
  isLeast_seven

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (8 + i) ∣ ∏ i ∈ Finset.range k, (8 + k + i) } 8171 :=
  isLeast_eight

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (9 + i) ∣ ∏ i ∈ Finset.range k, (9 + k + i) } 8170 :=
  isLeast_nine

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (10 + i) ∣ ∏ i ∈ Finset.range k, (10 + k + i) } 45144 :=
  isLeast_ten

example : IsLeast
    { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (11 + i) ∣ ∏ i ∈ Finset.range k, (11 + k + i) } 45143 :=
  isLeast_eleven

/-- `n = 2`, `k = 5`: `2 · 3 · 4 · 5 · 6 = 720` divides `7 · 8 · 9 · 10 · 11 = 55440`. -/
example : ∏ i ∈ Finset.range 5, (2 + i) ∣ ∏ i ∈ Finset.range 5, (2 + 5 + i) := by
  simp [Finset.prod_range_succ]

/-- `n = 2`, `k = 4`: `2 · 3 · 4 · 5 = 120` does not divide `6 · 7 · 8 · 9 = 3024`. -/
example : ¬ ∏ i ∈ Finset.range 4, (2 + i) ∣ ∏ i ∈ Finset.range 4, (2 + 4 + i) := by
  simp [Finset.prod_range_succ]

end ErdosSwarm.Erdos389Small

/--
info: 'ErdosSwarm.Erdos389Small.erdos_389_of_le_eleven' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos389Small.erdos_389_of_le_eleven

/--
info: 'ErdosSwarm.Erdos389Small.mehta_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos389Small.mehta_four

/--
info: 'ErdosSwarm.Erdos389Small.isLeast_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos389Small.isLeast_ten
