import ErdosSwarm

/-!
# Erdős #530, 93/100 plan G1b′: the reference packed local row and the node read by `cost`

Imports only the library root. Restates the lane identity of the placed reference row, the
20-bit bound, the shift specialization and its use in the packed-cost soundness theorem, then
evaluates the packed numbers in the kernel: placements on both sides of center `191` (`i = 100`, `190`, `191`, `300`), nodes at distance
`191` and `192` from the center, a node outside the host where the scalar entry is not zero,
and the two clipping regressions of the lookup (688 and 835).
-/

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.SegmentRow
  ErdosSwarm.Erdos530Gap93.SegmentPack
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones place dropLanes)
open ErdosSwarm.Erdos530Gap94.GridSound (lane Small)

-- `placed` is the expression `cost` masks its local row with.
example (n i row : ℕ) : placed n i row =
    ((if i ≥ 191 then place row (i - 191) else dropLanes row (191 - i)) &&& low (n + 1)) := rfl

-- Source lanes: node `i + k - 191`, zero for negative nodes.
example (n i : ℕ) (segs : List (ℕ × ℕ)) (k : ℕ) :
    lane (packedRow n i segs) k =
      if k < 383 then (if 191 ≤ i + k then entry n i segs (i + k - 191) else 0) else 0 :=
  lane_packedRow n i segs k

-- The lane identity on the host and zero after it.
example (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) :
    lane (placed n i (packedRow n i segs)) j = if j ≤ n then entry n i segs j else 0 :=
  lane_placed n i segs j

-- Distances `≥ 192` are outside the window, where the entry vanishes.
example {n i j : ℕ} (segs : List (ℕ × ℕ)) (hr : 192 ≤ Nat.dist j i) : entry n i segs j = 0 :=
  entry_eq_zero segs hr

-- The 20-bit bound.
example (n i : ℕ) (segs : List (ℕ × ℕ)) (j : ℕ) :
    lane (placed n i (packedRow n i segs)) j ≤ 2 ^ 20 - 1 := lane_placed_le n i segs j
example (n i : ℕ) (segs : List (ℕ × ℕ)) : Small n 20 (placed n i (packedRow n i segs)) :=
  small_placed n i segs

-- The shift specialization: every shift of a listed segment, endpoints included.
example {n i s : ℕ} {segs : List (ℕ × ℕ)} {a b : ℕ} (hmem : (a, b) ∈ segs) (has : a ≤ s)
    (hsb : s ≤ b) (j : Nodes n) :
    (lane (placed n i (packedRow n i segs)) j.val : ℝ) / 4096 ≤ localRow n i s j :=
  lane_placed_le_localRow hmem has hsb j

-- `placed` is the local row of the packed-cost soundness theorem, which the reference row feeds.
example (n i row : ℕ) : placed n i row = CombinedDecoder.placedRow n i row := rfl
open CombinedDecoder in
example {n i s a b : ℕ} {segs : List (ℕ × ℕ)} (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b)
    (tb : Tables) (cuts : List ℕ) (ht : tb.finalTents = tableSpec.finalTents) (hn₀ : 288 ≤ n)
    (hn₁ : n ≤ 1536) (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    (hcost : cost tb n i (packedRow n i segs) cuts ≤ limit n) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * placedRow n i (packedRow n i segs)) cuts
    let z := fun j : Nodes n => (lane c j.val : ℝ) / 65536
    RowOK n i s z ∧ ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z :=
  rowOK_and_shoulders_of_cost_packedRow hmem has hsb tb cuts ht hn₀ hn₁ hcuts hcost

/- ## Kernel evaluation of the packed numbers -/

-- Regressions: `(288, 100, [(0, 36)], j = 65)` gives 688 (center left of 191, `dropLanes`),
-- `(768, 0, [(647, 649)], j = 120)` gives 835.
example : lane (placed 288 100 (packedRow 288 100 [(0, 36)])) 65 = 688 := by decide +kernel
example : lane (placed 768 0 (packedRow 768 0 [(647, 649)])) 120 = 835 := by decide +kernel

-- The host's last node keeps its entry; the next node is masked although its entry is `3`.
example : lane (placed 288 100 (packedRow 288 100 [(0, 36)])) 288 = 4 := by decide +kernel
example : entry 288 100 [(0, 36)] 289 = 3 := by decide +kernel
example : lane (placed 288 100 (packedRow 288 100 [(0, 36)])) 289 = 0 := by decide +kernel

-- Both sides of center 191: `i = 191` places with offset 0, `i = 190` drops one lane.
example : lane (placed 768 191 (packedRow 768 191 [(320, 327)])) 0 = 4 := by decide +kernel
example : entry 768 191 [(320, 327)] 0 = 4 := by decide +kernel
example : lane (placed 768 190 (packedRow 768 190 [(320, 327)])) 0 = 8 := by decide +kernel
example : entry 768 190 [(320, 327)] 0 = 8 := by decide +kernel
example : lane (placed 768 190 (packedRow 768 190 [(320, 327)])) 381 = 4 := by decide +kernel
example : lane (placed 768 190 (packedRow 768 190 [(320, 327)])) 382 = 0 := by decide +kernel

-- Center 300 (`place` by 109 lanes): the center, distance 191 on both sides, and 192.
example : lane (placed 768 300 (packedRow 768 300 [(320, 327), (442, 449)])) 300 = 281139 := by
  decide +kernel
example : lane (placed 768 300 (packedRow 768 300 [(320, 327), (442, 449)])) 340 = 3228 := by
  decide +kernel
example : lane (placed 768 300 (packedRow 768 300 [(320, 327), (442, 449)])) 109 = 4 := by
  decide +kernel
example : lane (placed 768 300 (packedRow 768 300 [(320, 327), (442, 449)])) 491 = 4 := by
  decide +kernel
example : lane (placed 768 300 (packedRow 768 300 [(320, 327), (442, 449)])) 108 = 0 := by
  decide +kernel
example : lane (placed 768 300 (packedRow 768 300 [(320, 327), (442, 449)])) 492 = 0 := by
  decide +kernel

-- The regression bound through the packed lane, at the opponent's shift `s = 35`.
example : ((688 : ℕ) : ℝ) / 4096 ≤ localRow 288 100 35 ⟨65, by norm_num⟩ := by
  have h := lane_placed_le_localRow (n := 288) (i := 100) (s := 35) (segs := [(0, 36)])
    (a := 0) (b := 36) (by simp) (by norm_num) (by norm_num) ⟨65, by norm_num⟩
  rwa [show lane (placed 288 100 (packedRow 288 100 [(0, 36)])) 65 = 688 by decide +kernel] at h

/- ## Axioms -/

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentPack.lane_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lane_placed

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentPack.lane_placed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lane_placed_le

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentPack.small_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small_placed

/--
info: 'ErdosSwarm.Erdos530Gap93.SegmentPack.lane_placed_le_localRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lane_placed_le_localRow

/--
info: 'ErdosSwarm.Erdos530Gap93.SegmentPack.rowOK_and_shoulders_of_cost_packedRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rowOK_and_shoulders_of_cost_packedRow
