import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos677Small`

FC `677.lean`, `erdos_677`, restated token for token and checked against its `type_of%` by `rfl`.
The two theorems are then applied to the FC statement, the checkers are evaluated on Erdős's
examples, on a prime stop and on a pair that the divisibility filter passes, and the axioms are
pinned.
-/

namespace Erdos677

open Finset

example : (type_of% Erdos677.erdos_677) =
    ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k := rfl

example : ∀ (m n k : ℕ), m ≤ 1000 → k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k :=
  ErdosSwarm.Erdos677Small.erdos_677_le_1000

example : (type_of% Erdos677.erdos_677) ↔
    ∀ (m n k : ℕ), 1000 < m → k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k :=
  ErdosSwarm.Erdos677Small.erdos_677_iff_gt_1000

-- Erdős's examples `M(4, 3) = M(13, 2)` and `M(3, 4) = M(19, 2)` (different `k`, so allowed).
example : ErdosSwarm.Erdos677Small.lcmL 4 3 = 210 ∧ ErdosSwarm.Erdos677Small.lcmL 13 2 = 210 ∧
    ErdosSwarm.Erdos677Small.lcmL 3 4 = 420 ∧ ErdosSwarm.Erdos677Small.lcmL 19 2 = 420 := by decide
-- `m = 23`: `24, 25, 26, 27, 28` are composite and `29` is prime, so `k` runs over `1..5` and the
-- walk stops at `k = 6`.
example : ErdosSwarm.Erdos373Suranyi.isPrimeTD 28 = false ∧
    ErdosSwarm.Erdos373Suranyi.isPrimeTD 29 = true := by decide
example : ErdosSwarm.Erdos677Small.kLoop 23 24 1 = true := by decide
-- `n = 5` passes the filter for `(m, k) = (23, 2)` (`6 ∣ 24 · 25 = 600`), and the full `lcm` differs.
example : ErdosSwarm.Erdos677Small.lcmL 23 2 = 600 ∧ 600 % 6 = 0 ∧
    ErdosSwarm.Erdos677Small.lcmL 5 2 = 42 := by decide
-- A target that does occur is caught: `M(0, 2) = 2` appears for `n = 0`, so `nLoop` fails on it.
example : ErdosSwarm.Erdos677Small.nLoop 2 2 1 = false := by decide

/-- info: 'ErdosSwarm.Erdos677Small.erdos_677_le_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos677Small.erdos_677_le_1000

/-- info: 'ErdosSwarm.Erdos677Small.erdos_677_iff_gt_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos677Small.erdos_677_iff_gt_1000

end Erdos677
