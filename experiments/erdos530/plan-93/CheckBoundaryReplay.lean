import ErdosSwarm

/-!
# Endpoint replay for the two boundary lengths of the 93/100 plan

Run this from the repository root to reproduce the two endpoint lists in order.

```sh
for n in 769 1536
do
  awk -F: -v n="$n" '$1 == n {print $4}' experiments/erdos530/plan-93/batch-boundary-specs.txt | paste -sd, -
done
```

The kernel comparison below also checks each reconstructed left endpoint and shoulder cut
against the committed records.
-/

open ErdosSwarm.Erdos530Gap93
open BoundaryReplay CombinedDecoder EdgeCenters EdgeCover

private def recordLines (a b : ℕ) (ends : List ℕ) : List String :=
  (intervalsFrom 0 ends).map fun (lo, hi) =>
    s!"{a+b}:{a}:{lo}:{hi}:" ++ String.intercalate "," ((armCuts a b).map toString)

example : String.intercalate "\n" (recordLines 1 768 ends769 ++ recordLines 768 768 ends1536)
    ++ "\n" = (include_str "batch-boundary-specs.txt") := by decide +kernel

example : ends769.length = 28 ∧ ends1536.length = 10 ∧
    shiftCount 769 = 655 ∧ shiftCount 1536 = 655 := by decide

example {tb : Tables} (ht : tb.finalTents = tableSpec.finalTents)
    {a b : ℕ} {row : List (ℕ × ℕ) → ℕ}
    (hrow : ∀ segs, row segs = FastLookup.fastRow (a + b) a segs)
    (hn₀ : 288 ≤ a + b) (hn₁ : a + b ≤ 1536) {ends : List ℕ}
    (h : checkEnds tb row a b ends = true) :
    ∀ s ≤ a + b, (s ≤ 327 ∨ a + b < s + 327) →
      ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
        (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c) :=
  rows_of_checkEnds ht hrow hn₀ hn₁ h

example : LengthRows 769 := lengthRows_769
example : LengthRows 1536 := lengthRows_1536

example (s : ℕ) (hs : s ≤ 769) (he : s ≤ 327 ∨ 769 < s + 327) :
    ∃ c : Nodes 769 → ℝ, RowOK 769 1 s c ∧ Shoulder 1 385 c := by
  obtain ⟨c, hrow, hr, _⟩ := lengthRows_769 1 (by decide) s hs he
  exact ⟨c, hrow, hr rfl⟩

example (s : ℕ) (hs : s ≤ 1536) (he : s ≤ 327 ∨ 1536 < s + 327) :
    ∃ c : Nodes 1536 → ℝ,
      RowOK 1536 768 s c ∧ Shoulder 768 1152 c ∧ Shoulder 768 384 c := by
  obtain ⟨c, hrow, hr, hl⟩ := lengthRows_1536 768 (by decide) s hs he
  exact ⟨c, hrow, hr rfl, hl rfl⟩

-- Dropping the last endpoint leaves some edge shifts uncovered.
example : checkEnds ReplayTables.decoder (ReplayTables.row 769 1) 1 768 ends769.dropLast =
    false := by decide +kernel

-- Merging the first two intervals preserves the partition and exceeds the cost limit.
example : checkCover 769 (fun _ => true) (intervalsFrom 0 ends769.tail) = true ∧
    limit 769 < cost ReplayTables.decoder 769 1
      (ReplayTables.row 769 1 (segments 769 0 504)) (armCuts 1 768) ∧
    checkEnds ReplayTables.decoder (ReplayTables.row 769 1) 1 768 ends769.tail = false := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.BoundaryReplay.rows_of_checkEnds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rows_of_checkEnds

/-- info: 'ErdosSwarm.Erdos530Gap93.BoundaryReplay.lengthRows_769' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lengthRows_769

/-- info: 'ErdosSwarm.Erdos530Gap93.BoundaryReplay.lengthRows_1536' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lengthRows_1536
