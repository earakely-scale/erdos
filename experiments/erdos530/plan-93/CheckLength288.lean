import ErdosSwarm

/-!
# Length-288 witnesses and certificate checks for Erdős #530

The endpoint blocks are expanded back to the committed records. The two cost
examples use the tightest passing interval and an over-limit merge at center zero.
-/

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.Length288

example (i s : ℕ) (hi : 2 * i ≤ 288) (hs : s ≤ 288) :
    ∃ c : Nodes 288 → ℝ, RowOK 288 i s c := rows hi hs

example : EdgeCenters.LengthRows 288 := lengthRows

example (s : ℕ) (hs : s ≤ 288) :
    (∃ c : Nodes 288 → ℝ, RowOK 288 0 s c) ∧
    (∃ c : Nodes 288 → ℝ, RowOK 288 35 s c) ∧
    (∃ c : Nodes 288 → ℝ, RowOK 288 144 s c) :=
  ⟨rows (by decide) hs, rows (by decide) hs, rows (by decide) hs⟩

example : endpoints.length = 145 ∧ (endpoints.map List.length).sum = 1885 := by decide +kernel

private def fromEndpoints (ends : List ℕ) : List (ℕ × ℕ) :=
  (0 :: ends.map (· + 1)).zip ends

private def expandedSpecs : String :=
  String.join (endpoints.zipIdx.flatMap fun (ends, i) =>
    (fromEndpoints ends).map fun (lo, hi) => s!"288:{i}:{lo}:{hi}\n")

#guard expandedSpecs == (include_str "batch-288-specs.txt")

open CombinedDecoder (cost limit)
open ReplayTables (decoder row)

-- The smallest slack occurs at center 35, on indices 42 through 110.
example : limit 288 - cost decoder 288 35 (row 288 35 [(42, 110)]) [] = 233116819 := by
  decide +kernel

-- Removing 65 merges 0..65 and 66..135. The cover still partitions all shifts.
example : (endpoints.getD 0 []).take 2 = [65, 135] := by decide
example : EdgeCover.checkCover 288 (fun _ => true)
    (fromEndpoints ((endpoints.getD 0 []).drop 1)) = true := by decide +kernel
example : checkCenter 0 ((endpoints.getD 0 []).drop 1) = false := by decide +kernel
example :
    let merged := cost decoder 288 0 (row 288 0 [(0, 135)]) []
    merged = 279246803592618 ∧ limit 288 = 274832895686737 ∧ limit 288 < merged := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.Length288.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.Length288.rows

/-- info: 'ErdosSwarm.Erdos530Gap93.Length288.lengthRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.Length288.lengthRows
