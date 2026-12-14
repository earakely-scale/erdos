import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos373Suranyi`

FC `373.lean`, `erdos_373.variants.suranyi`, restated token for token and checked against its
`type_of%` by `rfl`. The two theorems are then applied to the FC set, the checkers are evaluated
on the solution `(10, 7, 6)`, on a prime stop and on a wrong value, and the axioms are pinned.
-/

namespace Erdos373

open scoped Nat

example : (type_of% Erdos373.erdos_373.variants.suranyi) =
    ({(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)}) := rfl

example :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ∩
        {x | x.1 ≤ 10000} = {(10, 7, 6)} :=
  ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_inter_le_10000

example : (type_of% Erdos373.erdos_373.variants.suranyi) ↔
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ∩
      {x | 10000 < x.1} = ∅ :=
  ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_iff_gt_10000

-- At `n = 10`, `a = 7`: `Q = 10! / 7! = 720 = 6!`, so `bLoop` passes only because of the
-- allowed triple; at `n = 11`, `a = 7` the same `Q = 720` is rejected.
example : ErdosSwarm.Erdos373Suranyi.bLoop 10 7 720 12 2 2 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.bLoop 11 7 720 13 2 2 = false := by decide
-- `n = 10`: the scan checks `a = 8, 7` and stops at `a = 6` because `7` is prime.
example : ErdosSwarm.Erdos373Suranyi.scanDown 10 10 8 90 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.isPrimeTD 7 = true := by decide
example : ErdosSwarm.Erdos373Suranyi.isPrimeTD 9 = false := by decide
-- A wrong `Q` (here `n = 11` with `11! / 9! = 110` replaced by `720`) would be caught.
example : ErdosSwarm.Erdos373Suranyi.scanDown 11 11 9 720 = false := by decide

/-- info: 'ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_inter_le_10000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_inter_le_10000

/-- info: 'ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_iff_gt_10000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos373Suranyi.erdos_373_suranyi_iff_gt_10000

end Erdos373
