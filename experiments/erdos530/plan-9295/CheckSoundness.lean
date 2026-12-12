import ErdosSwarm

/-!
# Endpoint certificates for the 0.9295 row

The eleven inclusive right endpoints are the `300:29` records in `sample-300.txt`.
The checked integer costs supply a real row witness for each of the 301 shifts.
At length 1536 the command `python3 -B specs.py out.txt 1536:768:768` generates the
ten records below. Both arms require a shoulder at this center.
-/

namespace ErdosSwarm.Erdos530Gap9295.CheckSoundness

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.CombinedDecoder (Tables)

private def ends : List ℕ := [20, 27, 65, 173, 196, 210, 222, 235, 250, 279, 300]

private theorem center29_passes :
    checkEnds9295 ReplayTables.decoder (ReplayTables.row 300 29) 29 271 ends = true := by
  decide +kernel

example (s : ℕ) (hs : s ≤ 300) : ∃ c : Nodes 300 → ℝ, RowOK 300 29 s c := by
  obtain ⟨c, hrow, _, _⟩ := rows_of_checkEnds9295 (a := 29) (b := 271)
    (congrArg Tables.finalTents ReplayTables.decoder_eq) (ReplayTables.row_eq 300 29)
    (by decide) (by decide) center29_passes s hs (Or.inl (by omega))
  exact ⟨c, hrow⟩

example (s : ℕ) (c : Nodes 300 → ℝ) :
    RowOK 300 29 s c ↔ rowCost 300 29 s c ≤ 300 - 240 * (2721 / 10000) := Iff.rfl

private def cappedEnds : List ℕ := [48, 71, 96, 131, 468, 544, 571, 595, 624, 654]

example (s : ℕ) (hs : s ≤ 1536) (edge : s ≤ 327 ∨ 1536 < s + 327) :
    ∃ c : Nodes 1536 → ℝ, RowOK 1536 768 s c ∧ Shoulder 768 1152 c ∧ Shoulder 768 384 c := by
  obtain ⟨c, hrow, hright, hleft⟩ := rows_of_checkEnds9295 (a := 768) (b := 768)
    (congrArg Tables.finalTents ReplayTables.decoder_eq) (ReplayTables.row_eq 1536 768)
    (ends := cappedEnds) (by decide) (by decide) (by decide +kernel) s hs edge
  exact ⟨c, hrow, hright rfl, hleft rfl⟩

example : checkEnds9295 ReplayTables.decoder (ReplayTables.row 1536 768) 768 768
    BoundaryReplay.ends1536 = false := by decide +kernel

end ErdosSwarm.Erdos530Gap9295.CheckSoundness
