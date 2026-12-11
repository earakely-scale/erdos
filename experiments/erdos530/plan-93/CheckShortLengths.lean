import ErdosSwarm

/-!
# Edge rows at the lengths 296 through 640: witnesses and certificate checks for Erdős #530

The fixture specializes both end lengths and one interior center, re-serializes two endpoint
files byte for byte, checks the interval counts, the tightest interval over all 44 lengths
and an over-limit merge, and pins the axioms.
-/

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.ShortLengths

example : ∀ n, 296 ≤ n → n ≤ 640 → 8 ∣ n → EdgeCenters.LengthRows n := lengthRows

example : EdgeCenters.LengthRows 296 := lengthRows 296 (by decide) (by decide) (by decide)
example : EdgeCenters.LengthRows 640 := lengthRows 640 (by decide) (by decide) (by decide)
example : EdgeCenters.LengthRows 296 := L296.lengthRows
example : EdgeCenters.LengthRows 640 := L640.lengthRows

-- Both end centers of both end lengths, and the interior center 129 of length 480.
example (s : ℕ) (hs : s ≤ 296) :
    (∃ c : Nodes 296 → ℝ, RowOK 296 0 s c) ∧ (∃ c : Nodes 296 → ℝ, RowOK 296 148 s c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := L296.lengthRows 0 (by decide +kernel) s hs (by omega); exact ⟨c, hc⟩
  · obtain ⟨c, hc, -⟩ := L296.lengthRows 148 (by decide +kernel) s hs (by omega); exact ⟨c, hc⟩

example (s : ℕ) (hs : s ≤ 640) :
    (∃ c : Nodes 640 → ℝ, RowOK 640 0 s c) ∧ (∃ c : Nodes 640 → ℝ, RowOK 640 320 s c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := L640.lengthRows 0 (by decide +kernel) s hs (by omega); exact ⟨c, hc⟩
  · obtain ⟨c, hc, -⟩ := L640.lengthRows 320 (by decide +kernel) s hs (by omega); exact ⟨c, hc⟩

example (s : ℕ) (hs : s ≤ 480) : ∃ c : Nodes 480 → ℝ, RowOK 480 129 s c := by
  obtain ⟨c, hc, -⟩ := lengthRows 480 (by decide) (by decide) (by decide) 129
    (by decide +kernel) s hs (by omega)
  exact ⟨c, hc⟩

-- Re-serializing the parsed endpoints gives the committed files back byte for byte.
private def serialize (ends : List (List ℕ)) : String :=
  String.join (ends.zipIdx.map fun (e, i) => s!"{i}:{",".intercalate (e.map toString)}\n")

#guard serialize L296.endpoints == (include_str "short-ends/296.txt")
#guard serialize L640.endpoints == (include_str "short-ends/640.txt")

example : L296.endpoints.length = 149 ∧ (L296.endpoints.map List.length).sum = 1829 := by
  decide +kernel
example : L640.endpoints.length = 321 ∧ (L640.endpoints.map List.length).sum = 3218 := by
  decide +kernel

open CombinedDecoder (cost limit)
open ReplayTables (decoder row)

-- The least slack over all 44 lengths is at length 480, center 129, on shifts 271 through 379.
example : L480.endpoints.getD 129 [] = [59, 88, 113, 270, 379, 410, 441, 480] := by decide +kernel
example : limit 480 - cost decoder 480 129 (row 480 129 [(271, 379)]) [] = 1351988 := by
  decide +kernel

-- Removing the first endpoint of center 0 at length 640 merges its first two intervals.
-- The partition stays complete, but the merged interval goes over the limit.
example : (L640.endpoints.getD 0 []).take 2 = [416, 484] := by decide +kernel
example : EdgeCover.checkCover 640 (fun _ => true)
    (BoundaryReplay.intervalsFrom 0 ((L640.endpoints.getD 0 []).drop 1)) = true := by
  decide +kernel
example : checkCenter 640 0 ((L640.endpoints.getD 0 []).drop 1) = false := by decide +kernel
example : limit 640 < cost decoder 640 0 (row 640 0 [(0, 484)]) [] := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530Gap93.ShortLengths.lengthRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.ShortLengths.lengthRows

/-- info: 'ErdosSwarm.Erdos530Gap93.ShortLengths.L640.lengthRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.ShortLengths.L640.lengthRows
