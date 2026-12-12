import ErdosSwarm

/-!
# Odd capped arms and the even-length reduction for Erdős #530

The extreme arms below test the last shift of the left edge and the first
shift of the right edge. Each witness carries the required right shoulder.
-/

namespace ErdosSwarm.Erdos530Gap9295.CheckOddCapped

open ErdosSwarm.Erdos530Gap93 (Nodes Shoulder)

example : ∀ a ≤ 768, Odd a → ∀ s ≤ a + 768, (s ≤ 327 ∨ a + 768 < s + 327) →
    ∃ c : Nodes (a + 768) → ℝ, RowOK (a + 768) a s c ∧ Shoulder a (a + 384) c :=
  odd_capped_rows

example : ∃ c : Nodes 769 → ℝ, RowOK 769 1 327 c ∧ Shoulder 1 385 c :=
  odd_capped_rows 1 (by decide) (by decide) 327 (by decide) (by decide)

example : ∃ c : Nodes 1535 → ℝ, RowOK 1535 767 1209 c ∧ Shoulder 767 1151 c :=
  odd_capped_rows 767 (by decide) (by decide) 1209 (by decide) (by decide)

example (h : ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → 2 ∣ a + b → ∀ s ≤ a + b,
    (s ≤ 327 ∨ a + b < s + 327) → ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)) :
    EdgeRows := edgeRows_of_even h

-- The smallest integer margin from the independent scalar replay spans the edge-shift gap.
open ErdosSwarm.Erdos530Gap93 in
example : CombinedDecoder.cost ReplayTables.decoder 1471 703
    (ReplayTables.row 1471 703 (EdgeCover.segments 1471 134 475)) (EdgeCover.armCuts 703 768)
      + 1188113633 = limit9295 1471 := by decide +kernel

-- The first odd arm's old 93/100 certificate fails the tighter cutoff.
open ErdosSwarm.Erdos530Gap93 in
example : checkEnds9295 ReplayTables.decoder (ReplayTables.row 769 1) 1 768
    BoundaryReplay.ends769 = false := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap9295.odd_capped_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odd_capped_rows

/-- info: 'ErdosSwarm.Erdos530Gap9295.edgeRows_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeRows_of_even

end ErdosSwarm.Erdos530Gap9295.CheckOddCapped
