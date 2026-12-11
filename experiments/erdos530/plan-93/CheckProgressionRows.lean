import ErdosSwarm

/-!
# Endpoint replay at the six progression lengths 648 through 688

Run this from the repository root to regenerate the records and the endpoint modules.

```sh
dir=experiments/erdos530/plan-93
out=$(mktemp -d)
python3 -B "$dir/batch.py" "$out/specs.txt" --length 648 --length 656 --length 664 \
  --length 672 --length 680 --length 688
cmp "$dir/batch-progression-specs.txt" "$out/specs.txt"
mkdir "$out/lean"
python3 -B "$dir/progression_emit.py" "$out/specs.txt" "$out/lean"
diff -r ErdosSwarm/Erdos530Gap93/ProgressionRows "$out/lean" -x Basic.lean
```
-/

open ErdosSwarm.Erdos530Gap93
open ProgressionRows BoundaryReplay CombinedDecoder EdgeCenters EdgeCover

example {n : ℕ} (h₀ : 648 ≤ n) (h₁ : n ≤ 688) (h8 : 8 ∣ n) : LengthRows n :=
  lengthRows_648_688 h₀ h₁ h8

example : LengthRows 648 := lengthRows_648
example : LengthRows 688 := lengthRows_688

-- The centers are `0, …, n / 2`, one endpoint list each, and 20,158 intervals in all.
example : centers 648 = List.range 325 ∧ centers 656 = List.range 329 ∧
    centers 688 = List.range 345 := by decide +kernel

example : [ends648, ends656, ends664, ends672, ends680, ends688].map List.length =
    [325, 329, 333, 337, 341, 345] := by decide +kernel

example : [ends648, ends656, ends664, ends672, ends680, ends688].map
    (fun e => (e.map List.length).sum) = [3259, 3299, 3339, 3379, 3421, 3461] := by
  decide +kernel

-- The edge shifts cover all of `0, …, 648`. At 656 the shifts 328 and 329 are not edge shifts.
example : shiftCount 648 = 649 ∧ shiftCount 656 = 655 ∧ shiftCount 688 = 655 := by decide

example : ¬(328 ≤ 327 ∨ 656 < 328 + 327) ∧ ¬(329 ≤ 327 ∨ 656 < 329 + 327) := by decide

example : segments 648 0 430 = [(0, 430)] := by decide

-- A crossing interval at 656: the first interval of center 0 is the edge indices 0 … 430,
-- the physical shifts 0 … 327 and 330 … 432, and its cost is within the limit.
example : (ends656.getD 0 []).head? = some 430 ∧
    segments 656 0 430 = [(0, 327), (330, 432)] ∧
    cost ReplayTables.decoder 656 0 (ReplayTables.row 656 0 [(0, 327), (330, 432)])
      (armCuts 0 656) ≤ limit 656 := by
  decide +kernel

-- The replay supplies rows on both sides of the gap at center 0 of length 656.
example : (∃ c : Nodes 656 → ℝ, RowOK 656 0 327 c) ∧ ∃ c : Nodes 656 → ℝ, RowOK 656 0 330 c :=
  ⟨(lengthRows_656 0 (by decide +kernel) 327 (by decide) (by decide)).imp fun _ h => h.1,
    (lengthRows_656 0 (by decide +kernel) 330 (by decide) (by decide)).imp fun _ h => h.1⟩

-- The boundary lengths, specialized to their last centers.
example (s : ℕ) (hs : s ≤ 648) : ∃ c : Nodes 648 → ℝ, RowOK 648 324 s c :=
  (lengthRows_648 324 (by decide +kernel) s hs (by omega)).imp fun _ h => h.1

example (s : ℕ) (hs : s ≤ 688) (he : s ≤ 327 ∨ 688 < s + 327) :
    ∃ c : Nodes 688 → ℝ, RowOK 688 344 s c :=
  (lengthRows_688 344 (by decide +kernel) s hs he).imp fun _ h => h.1

-- Dropping the last endpoint of center 0 at 656 leaves edge shifts uncovered.
example : checkEnds ReplayTables.decoder (ReplayTables.row 656 0) 0 656
    (ends656.getD 0 []).dropLast = false := by decide +kernel

-- Merging its first two intervals (edge indices 0 … 498) exceeds the cost limit, and the
-- replay at center 0 then fails, so the first chunk of length 656 fails too.
example : limit 656 < cost ReplayTables.decoder 656 0
      (ReplayTables.row 656 0 (segments 656 0 498)) (armCuts 0 656) ∧
    checkEnds ReplayTables.decoder (ReplayTables.row 656 0) 0 656
      (ends656.getD 0 []).tail = false ∧
    rangeEndsOK 656 0 1 [(ends656_0.getD 0 []).tail] = false := by
  decide +kernel

-- Each chunk theorem restated: centers `0, …, 7` of length 656, and the last chunk of 688.
example : rangeEndsOK 656 0 8 ends656_0 = true := ok656_0
example : rangeEndsOK 688 344 1 ends688_43 = true := ok688_43

-- Chunk `k` of length 656 starts at center `8 k`: its first list is that of center `8 k`.
example : ends656_0.length = 8 ∧ ends656_40.length = 8 ∧ ends656_41.length = 1 ∧
    ends656.getD 320 [] = ends656_40.getD 0 [] ∧ ends656.getD 328 [] = ends656_41.getD 0 [] := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.ProgressionRows.lengthRows_648_688' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lengthRows_648_688

/-- info: 'ErdosSwarm.Erdos530Gap93.ProgressionRows.centerRows_of_rangeEndsOK' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centerRows_of_rangeEndsOK
