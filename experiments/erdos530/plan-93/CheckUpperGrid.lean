import ErdosSwarm

/-!
# The upper progression lengths of the Erdős #530 edge-row certificate
-/

open ErdosSwarm.Erdos530Gap93
open EdgeCenters EdgeCover

example (n : ℕ) (hlo : 1024 ≤ n) (hhi : n ≤ 1536) (h8 : 8 ∣ n) : LengthRows n :=
  UpperGrid.lengthRows n hlo hhi h8

private def upperLengths := (List.range' 128 65).map (8 * ·)

example : (include_str "upper-grid-ends.txt") = String.intercalate " " (UpperGrid.ends.map toString)
    ++ "\n" := by decide

example : UpperGrid.ends = [48, 71, 95, 130, 468, 544, 571, 595, 625, 654] ∧
    (upperLengths.map fun n => (centers n).length).sum = 8385 ∧
    (upperLengths.map fun n => (centers n).length * shiftCount n).sum = 5492175 := by
  decide +kernel

-- At the first length the interval straddling the missing physical shifts has two segments.
example : segments 1024 131 468 = [(131, 327), (698, 838)] := by decide

example (s : ℕ) (hs : s ≤ 1024) (he : s ≤ 327 ∨ 1024 < s + 327) :
    ∃ c : Nodes 1024 → ℝ, RowOK 1024 256 s c ∧ Shoulder 256 640 c := by
  obtain ⟨c, hc, hr, _⟩ := UpperGrid.lengthRows 1024 (by decide) (by decide) (by decide)
    256 (by decide) s hs he
  exact ⟨c, hc, hr rfl⟩

example : CenterRows 1280 576 :=
  UpperGrid.lengthRows 1280 (by decide) (by decide) (by decide) 576 (by decide)

example (s : ℕ) (hs : s ≤ 1536) (he : s ≤ 327 ∨ 1536 < s + 327) :
    ∃ c : Nodes 1536 → ℝ,
      RowOK 1536 768 s c ∧ Shoulder 768 1152 c ∧ Shoulder 768 384 c := by
  obtain ⟨c, hc, hr, hl⟩ := UpperGrid.lengthRows 1536 (by decide) (by decide) (by decide)
    768 (by decide) s hs he
  exact ⟨c, hc, hr rfl, hl rfl⟩

-- The independent integer verifier found its smallest slack on this split interval.
example : CombinedDecoder.limit 1536 - CombinedDecoder.cost ReplayTables.decoder 1536 768
    (ReplayTables.row 1536 768 (segments 1536 131 468)) (armCuts 768 768) = 93060360751 := by
  decide +kernel

-- Deleting the first endpoint keeps a complete partition, but the merged interval fails.
example : checkCover 1024 (fun _ => true) (BoundaryReplay.intervalsFrom 0 UpperGrid.ends.tail) = true ∧
    CombinedDecoder.limit 1024 < CombinedDecoder.cost ReplayTables.decoder 1024 256
      (ReplayTables.row 1024 256 (segments 1024 0 71)) (armCuts 256 768) ∧
    BoundaryReplay.checkEnds ReplayTables.decoder (ReplayTables.row 1024 256) 256 768
      UpperGrid.ends.tail = false := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.UpperGrid.lengthRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UpperGrid.lengthRows
