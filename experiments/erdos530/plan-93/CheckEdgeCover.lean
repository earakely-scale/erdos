import ErdosSwarm

/-!
# Edge indices, overlapping records and the two-cut center for Erdős #530

The ten records at `(n,i) = (1536,768)` come from `combined-specs.txt`. Their packed
five-tent costs give real row witnesses with both shoulders at every one of the 655 edge shifts.
-/

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.EdgeCover
open ErdosSwarm.Erdos530Gap93.CombinedDecoder

example (n s : ℕ) :
    (∃ k < min n 654 + 1, shiftAt n k = s) ↔ s ≤ n ∧ (s ≤ 327 ∨ n < s + 327) :=
  exists_index_iff n s

example (n lo hi s : ℕ) :
    (∃ p ∈ segments n lo hi, p.1 ≤ s ∧ s ≤ p.2) ↔
      ∃ k, lo ≤ k ∧ k ≤ hi ∧ shiftAt n k = s :=
  mem_segments_iff n lo hi s

-- The count stays at 655 across this boundary. The first omitted physical shift is 328.
example : shiftCount 654 = 655 ∧ shiftCount 655 = 655 ∧
    segments 654 0 654 = [(0, 654)] ∧ segments 655 0 654 = [(0, 327), (329, 655)] := by decide

example : (∃ k < shiftCount 654, shiftAt 654 k = 328) ∧
    ¬ ∃ k < shiftCount 655, shiftAt 655 k = 328 := by
  rw [exists_index_iff, exists_index_iff]
  decide

example : segments 768 325 330 = [(325, 327), (442, 444)] ∧
    segments 768 327 327 = [(327, 327)] ∧ segments 768 328 328 = [(442, 442)] ∧
    segments 768 533 535 = [(647, 649)] := by decide

example : checkCover 768 (fun _ => true) [(0, 324), (325, 330), (331, 654)] = true := by decide

-- Removing the middle record or sharing an endpoint fails the partition check.
example : checkCover 768 (fun _ => true) [(0, 324), (331, 654)] = false := by decide
example : checkCover 768 (fun _ => true) [(0, 325), (325, 330), (331, 654)] = false := by decide

-- A gap at the end, an empty interval and a failed record also invalidate a cover.
example : checkCover 768 (fun _ => true) [(0, 653)] = false := by decide
example : checkCover 768 (fun _ => true) [(0, 327), (328, 327), (328, 654)] = false := by decide
example : checkCover 768 (fun p => p.1 != 328) [(0, 327), (328, 654)] = false := by decide

example : armCuts 144 144 = [] ∧ armCuts 0 768 = [384] ∧
    armCuts 1 768 = [385] ∧ armCuts 768 768 = [1152, 384] := by decide

example {a b q : ℕ} (hq : q ∈ armCuts a b) :
    192 ≤ q ∧ q + 192 ≤ a + b ∧ Nat.dist q a = 384 := armCuts_valid hq

private def doubleCutRecords : List (ℕ × ℕ) :=
  [(0, 49), (50, 73), (74, 98), (99, 136), (137, 490), (491, 547), (548, 574),
    (575, 598), (599, 633), (634, 654)]

private theorem doubleCutPasses :
    checkCover 1536 (packedCostOK tableSpec 768 768) doubleCutRecords = true := by decide +kernel

example (s : ℕ) (hs : s ≤ 1536) (hedge : s ≤ 327 ∨ 1536 < s + 327) :
    ∃ c : Nodes 1536 → ℝ, RowOK 1536 768 s c ∧ Shoulder 768 1152 c ∧ Shoulder 768 384 c := by
  obtain ⟨c, hrow, hr, hl⟩ := rows_of_packed_cover tableSpec rfl (by decide) (by decide)
    doubleCutPasses s hs hedge
  exact ⟨c, hrow, hr rfl, hl rfl⟩

example (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents) (rs : ℕ → ℕ → List (ℕ × ℕ))
    (h : ∀ a b : ℕ, a ≤ b → b ≤ 768 → 288 ≤ a + b → (8 ∣ a + b ∨ b = 768) →
      checkCover (a + b) (fun p => decide (cost tb (a + b) a
        (SegmentPack.packedRow (a + b) a (segments (a + b) p.1 p.2)) (armCuts a b) ≤
        limit (a + b))) (rs a b) = true) : EdgeRows :=
  edgeRows_of_packed_covers tb ht rs h

/-- info: 'ErdosSwarm.Erdos530Gap93.EdgeCover.mem_segments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_segments_iff

/-- info: 'ErdosSwarm.Erdos530Gap93.EdgeCover.checked_interval_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_interval_of_edge

/-- info: 'ErdosSwarm.Erdos530Gap93.EdgeCover.armCuts_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms armCuts_valid

/-- info: 'ErdosSwarm.Erdos530Gap93.EdgeCover.rows_of_checkCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rows_of_checkCover

/--
info: 'ErdosSwarm.Erdos530Gap93.EdgeCover.edgeRows_of_packed_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edgeRows_of_packed_covers
