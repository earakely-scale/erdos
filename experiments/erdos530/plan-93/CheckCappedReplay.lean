import ErdosSwarm

/-!
# All capped-arm edge rows in the 93/100 plan for Erdős #530

The two boundary centers also have independently committed records. Reconstruct their
intervals and shoulder cuts from the capped endpoint lists, then compare every byte.
`BATCH.md` gives regeneration commands and measurements. `COMBINED.md` gives the
five-tent cost and its mathematical sources.
-/

open ErdosSwarm.Erdos530Gap93
open BoundaryReplay CappedReplay EdgeCenters EdgeCover

example : ∀ a ≤ 768, CenterRows (a + 768) a := capped_centerRows
example {n : ℕ} (h : ¬ 8 ∣ n) : LengthRows n := lengthRows_of_not_dvd h
example : LengthRows 1023 := lengthRows_of_not_dvd (by decide)
example : CenterRows 1024 256 := capped_centerRows 256 (by decide)

example : ((List.range 769).map fun a => (CappedData.ends a).length).sum = 7710 ∧
    ((List.range 769).map fun a => shiftCount (a + 768)).sum = 503695 := by decide +kernel

example {a s : ℕ} (ha : a ≤ 768) (hs : s ≤ a + 768) (he : s ≤ 327 ∨ a + 768 < s + 327) :
    ∃ c : Nodes (a + 768) → ℝ, RowOK (a + 768) a s c ∧ Shoulder a (a + 384) c := by
  obtain ⟨c, hrow, hr, _⟩ := capped_centerRows a ha s hs he
  exact ⟨c, hrow, hr (by omega)⟩

example {s : ℕ} (hs : s ≤ 1536) (he : s ≤ 327 ∨ 1536 < s + 327) :
    ∃ c : Nodes 1536 → ℝ, RowOK 1536 768 s c ∧ Shoulder 768 1152 c ∧ Shoulder 768 384 c := by
  obtain ⟨c, hrow, hr, hl⟩ := capped_centerRows 768 (by decide) s hs he
  exact ⟨c, hrow, hr rfl, hl rfl⟩

private def boundaryLines (a : ℕ) : List String :=
  (intervalsFrom 0 (CappedData.ends a)).map fun (lo, hi) =>
    s!"{a+768}:{a}:{lo}:{hi}:" ++ String.intercalate "," ((armCuts a 768).map toString)

example : CappedData.ends 1 = ends769 ∧ CappedData.ends 768 = ends1536 := by decide +kernel

example : String.intercalate "\n" (boundaryLines 1 ++ boundaryLines 768) ++ "\n" =
    (include_str "batch-boundary-specs.txt") := by decide +kernel

-- The independently computed smallest slack occurs in this interval across the shift gap.
example : (137, 491) ∈ intervalsFrom 0 (CappedData.ends 588) ∧
    CombinedDecoder.cost ReplayTables.decoder 1356 588
      (ReplayTables.row 1356 588 (segments 1356 137 491)) (armCuts 588 768) + 2447295 =
      CombinedDecoder.limit 1356 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.CappedReplay.capped_centerRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_centerRows

/-- info: 'ErdosSwarm.Erdos530Gap93.CappedReplay.lengthRows_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lengthRows_of_not_dvd
