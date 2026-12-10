import ErdosSwarm

/-!
# Erdős #530, 93/100 plan G1b′: the clipped shift segment bounds the real local row

Imports only the library root. Restates the main theorem and the pay-cap and depth-monotonicity
lemmas, replays the two known regressions of the lookup (688 and 835) against the scalar
`entry`, and checks an empty intersection, a two-segment boundary case and a record whose
shift indices cross the omitted interior shifts. The values agree with
`sample.local_row` (the Python oracle, full maximum over the shifts).
-/

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.SegmentRow

-- The main theorem: any `s` in any of the segments, endpoints included.
example {n i s : ℕ} {segs : List (ℕ × ℕ)} (j : Nodes n) {a b : ℕ}
    (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b) :
    (entry n i segs j.val : ℝ) / 4096 ≤ localRow n i s j :=
  entry_le_localRow j hmem has hsb

-- The height is `⌊4096 · 240 · K r⌋`, and the pay cap keeps `h + p - w` from truncating.
example (r : ℕ) : height r = ⌊4096 * 240 * K r⌋₊ := height_eq_floor r
example (r t : ℕ) : payNum r t ≤ height r := payNum_le_height r t
example (r t : ℕ) : payNum r t ≤ payCap r := payNum_le_payCap r t

-- Depth monotonicity of the accepted table.
example (r : ℕ) {t t' : ℕ} (h : t ≤ t') : payNum r t' ≤ payNum r t := payNum_antitone r h

-- Heights quoted in COMBINED.md and by the oracle: `HEIGHT[0] = 281139`, `HEIGHT[120] = 835`.
example : height 0 = 281139 := by decide +kernel
example : height 120 = 835 := by decide +kernel
example : height 192 = 0 := by decide +kernel

/- ## Regressions -/

-- 688 at `n = 288, i = 100, j = 65, s ∈ [0, 36]`: the image interval `[-35, 1]` meets
-- `[0, 288]` in `[0, 1]`, depth `0`, opponent `PAY[35][0] = 3005` (at `s = 35`);
-- `3527 + PAY[35][100] - 3005 = 3527 + 166 - 3005`.
example : segDepth 288 100 65 (0, 36) = some 0 := by decide +kernel
example : payNum 35 0 = 3005 := by decide +kernel
example : payNum 35 100 = 166 := by decide +kernel
example : height 35 = 3527 := by decide +kernel
example : entry 288 100 [(0, 36)] 65 = 688 := by decide +kernel

-- 835 at `n = 768, i = 0, j = 120, s ∈ [647, 649]` (shift indices 533–535): the image
-- interval `[767, 769]` is clipped to `[767, 768]`, depth `0`.
example : segDepth 768 0 120 (647, 649) = some 0 := by decide +kernel
example : entry 768 0 [(647, 649)] 120 = 835 := by decide +kernel

-- The bounds at both inclusive endpoints and at the opponent's shift `s = 35`.
example : ((688 : ℕ) : ℝ) / 4096 ≤ localRow 288 100 0 ⟨65, by norm_num⟩ := by
  have h := entry_le_localRow (n := 288) (i := 100) (s := 0) (segs := [(0, 36)]) ⟨65, by norm_num⟩
    (a := 0) (b := 36) (by simp) le_rfl (by norm_num)
  rwa [show entry 288 100 [(0, 36)] 65 = 688 by decide +kernel] at h
example : ((688 : ℕ) : ℝ) / 4096 ≤ localRow 288 100 35 ⟨65, by norm_num⟩ := by
  have h := entry_le_localRow (n := 288) (i := 100) (s := 35) (segs := [(0, 36)]) ⟨65, by norm_num⟩
    (a := 0) (b := 36) (by simp) (by norm_num) (by norm_num)
  rwa [show entry 288 100 [(0, 36)] 65 = 688 by decide +kernel] at h
example : ((835 : ℕ) : ℝ) / 4096 ≤ localRow 768 0 649 ⟨120, by norm_num⟩ := by
  have h := entry_le_localRow (n := 768) (i := 0) (s := 649) (segs := [(647, 649)])
    ⟨120, by norm_num⟩ (a := 647) (b := 649) (by simp) (by norm_num) le_rfl
  rwa [show entry 768 0 [(647, 649)] 120 = 835 by decide +kernel] at h

/- ## Boundary cases -/

-- Empty intersection: at `j = 0` the images `[-100, -50]` of `[0, 50]` miss `[0, 288]`,
-- no opponent, entry `2 · HEIGHT[100] = 2692`. Also a miss on the right.
example : segDepth 288 100 0 (0, 50) = none := by decide +kernel
example : opponents 288 100 0 [(0, 50)] = [] := by decide +kernel
example : entry 288 100 [(0, 50)] 0 = 2 * height 100 := by decide +kernel
example : entry 288 100 [(0, 50)] 0 = 2692 := by decide +kernel
example : segDepth 288 0 150 (200, 288) = none := by decide +kernel

-- Two segments, one missing and one meeting `[0, 288]` at its end `0` (images `[-10, 20]`):
-- `min(2 · 1346, 1346 + PAY[100][100] - PAY[100][0]) = 1346 + 65 - 1346`.
example : segDepth 288 100 0 (90, 120) = some 0 := by decide +kernel
example : entry 288 100 [(0, 50), (90, 120)] 0 = 65 := by decide +kernel

-- Shift indices 320–335 at `n = 768` cross the omitted interior shifts: values
-- `[320, 327] ∪ [442, 449]`. Every image is deeper than 135 there.
example : entry 768 300 [(320, 327), (442, 449)] 300 = 281139 := by decide +kernel
example : entry 768 300 [(320, 327), (442, 449)] 340 = 3228 := by decide +kernel
example : entry 768 0 [(320, 327), (442, 449)] 100 = 2692 := by decide +kernel
example : ((281139 : ℕ) : ℝ) / 4096 ≤ localRow 768 300 445 ⟨300, by norm_num⟩ := by
  have h := entry_le_localRow (n := 768) (i := 300) (s := 445)
    (segs := [(320, 327), (442, 449)]) ⟨300, by norm_num⟩ (a := 442) (b := 449) (by simp)
    (by norm_num) (by norm_num)
  rwa [show entry 768 300 [(320, 327), (442, 449)] 300 = 281139 by decide +kernel] at h

/- ## Axioms -/

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentRow.entry_le_localRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_le_localRow

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentRow.height_eq_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms height_eq_floor

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentRow.payNum_le_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payNum_le_height

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentRow.payNum_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payNum_antitone
