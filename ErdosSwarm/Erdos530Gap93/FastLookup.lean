import ErdosSwarm.Erdos530Gap93.LookupAssembly
import ErdosSwarm.Erdos530Gap93.SegmentPack
import ErdosSwarm.Erdos530Gap93.SegmentReads

/-!
# Soundness of the fast table lookup for the 93/100 certificate

The height row and the three families of payment rows pack the scalar functions used by
`experiments/erdos530/plan-93/sample_lookup.py`. The fast lookup agrees with the reference
packing on every lane that represents a nonnegative node. Placing the row drops any lanes
to the left of node zero, so the two packed inputs give the same cost and decoded witness.
-/

namespace ErdosSwarm.Erdos530Gap93.FastLookup

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.SegmentRow
open ErdosSwarm.Erdos530Gap93.SegmentPack (packedRow)
open ErdosSwarm.Erdos530Gap93.LookupAssembly (assemble segmentOpponent segmentTables)
open ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq)
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones)
open ErdosSwarm.Erdos530Gap94.GridSound (lane pack96 lane_pack Small ev_lane lane_and
  lane_place lane_drop)
open ErdosSwarm.Erdos530Gap428.Packed (ev)

/-- The kernel heights at the 383 offsets from `-191` through `191`. -/
def heightRow : ℕ := pack96 (fun k => height (Nat.dist k 191)) 383

/-- Pack the payment for each offset at its prescribed table depth. -/
def payRow (depth : ℕ → ℕ) : ℕ :=
  pack96 (fun k => payNum (Nat.dist k 191) (depth k)) 383

/-- Payments at the depth determined by the left endpoint, measured from node zero. -/
def leftRow (a : ℕ) : ℕ := payRow fun k => min 135 (a + k - 191)

/-- Payments at the depth determined by the right endpoint, at distance `t` from node `n`. -/
def rightRow (t : ℕ) : ℕ := payRow fun k => min 135 (t + 191 - k)

/-- Center payments at the common depth `d` of the record. -/
def centerRow (d : ℕ) : ℕ := payRow fun _ => d

/-- The lookup for a list of physical shift segments. `segmentTables` clips the endpoint
indices, and all records at the same clipped depth share the center row. -/
def fastRow (n i : ℕ) (segs : List (ℕ × ℕ)) : ℕ :=
  assemble (ones 383) heightRow (centerRow (min 135 (min i (n - i))))
    (segs.map (segmentTables n leftRow rightRow))

private theorem pack_spec {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k < 2 ^ 19) :
    Small n 19 (pack96 f (n + 1)) ∧
      ∀ k < n + 1, lane (pack96 f (n + 1)) k = f k := by
  obtain ⟨hlen, hd⟩ := lane_pack (len := n + 1) fun k _ => (hf k).trans (by decide)
  refine ⟨⟨hlen, fun k => ?_⟩, fun k hk => (hd k).trans (if_pos hk)⟩
  rw [hd]
  split_ifs
  · exact hf k
  · decide

private theorem height_lt (r : ℕ) : height r < 2 ^ 19 :=
  (SegmentPack.height_le_zero r).trans_lt (by rw [SegmentPack.height_zero]; decide)

private theorem height_spec : Small 382 19 heightRow ∧
    ∀ k < 383, lane heightRow k = height (Nat.dist k 191) :=
  pack_spec (n := 382) fun k => height_lt (Nat.dist k 191)

private theorem pay_spec (depth : ℕ → ℕ) : Small 382 19 (payRow depth) ∧
    ∀ k < 383, lane (payRow depth) k = payNum (Nat.dist k 191) (depth k) :=
  pack_spec (n := 382) fun k => (payNum_le_height _ _).trans_lt (height_lt (Nat.dist k 191))

private theorem small_endpoint (depth : ℕ → ℕ) : Small 382 20 (payRow depth) :=
  ⟨(pay_spec depth).1.1, fun k => ((pay_spec depth).1.2 k).trans (by decide)⟩

private theorem segmentOpponent_eq {k : ℕ} (hk : k < 383) (n : ℕ) :
    segmentOpponent n k leftRow rightRow = SegmentReads.laneRead n k := by
  funext seg
  simp only [segmentOpponent, SegmentReads.laneRead, leftRow, rightRow,
    (pay_spec _).2 k hk, SegmentReads.leftRead, SegmentReads.rightRead]

/-- Agreement on source lanes representing nonnegative nodes, including the tail past lane 382. -/
theorem lane_fastRow_eq {n i k : ℕ} {segs : List (ℕ × ℕ)} (hsrc : 191 ≤ i + k)
    (hsegs : ∀ ab ∈ segs, ab.2 ≤ n) :
    lane (fastRow n i segs) k = lane (packedRow n i segs) k := by
  rw [fastRow, LookupAssembly.lane_assemble_segments (crow := centerRow (min 135 (min i (n - i))))
    n leftRow rightRow segs height_spec.1 (pay_spec _).1
    (fun _ _ => small_endpoint _) (fun _ _ => small_endpoint _) k,
    SegmentPack.lane_packedRow]
  by_cases hk : k < 383
  · rw [if_pos hk, if_pos hk, SegmentPack.sourceLane, if_pos hsrc,
      SegmentReads.entry_eq_lookup (i := i) (j := i + k - 191) (k := k) hk (by omega) hsegs,
      segmentOpponent_eq hk, height_spec.2 k hk, centerRow, (pay_spec _).2 k hk]
    rfl
  · simp only [if_neg hk]

/-- Placement gives identical packed integers, including when a center lies within 191
nodes of either end of its host. -/
theorem placedRow_fastRow {n i : ℕ} {segs : List (ℕ × ℕ)}
    (hsegs : ∀ ab ∈ segs, ab.2 ≤ n) :
    placedRow n i (fastRow n i segs) = placedRow n i (packedRow n i segs) := by
  have digits (j : ℕ) :
      lane (placedRow n i (fastRow n i segs)) j = lane (placedRow n i (packedRow n i segs)) j := by
    simp only [placedRow, lane_and]
    apply congrArg (· &&& lane (low (n + 1)) j)
    by_cases hi : 191 ≤ i
    · simp only [if_pos hi, lane_place]
      split_ifs
      · exact lane_fastRow_eq (by omega) hsegs
      · rfl
    · simp only [if_neg hi, lane_drop]
      exact lane_fastRow_eq (by omega) hsegs
  calc
    _ = ev 96 (lane (placedRow n i (fastRow n i segs))) (n + 1) :=
      (ev_lane (SegmentPack.placed_lt n i _)).symm
    _ = ev 96 (lane (placedRow n i (packedRow n i segs))) (n + 1) := by rw [funext digits]
    _ = _ := ev_lane (SegmentPack.placed_lt n i _)

-- After the mask and the lane units are fixed, the remaining decoder depends only on `loc`.
private theorem forceN_congr_local (mask one : ℕ) (p q : ℕ → ℕ) (cont : ℕ → ℕ → ℕ → ℕ)
    (h : p mask = q mask) :
    forceN mask (fun m => forceN one (fun u => forceN (p m) (cont m u))) =
      forceN mask (fun m => forceN one (fun u => forceN (q m) (cont m u))) := by
  simpa only [forceN_eq] using congrArg (cont mask one) h

private theorem cost_congr_placed {n i x y : ℕ} (tb : Tables) (cuts : List ℕ)
    (h : placedRow n i x = placedRow n i y) : cost tb n i x cuts = cost tb n i y cuts := by
  unfold cost
  apply forceN_congr_local
  exact h

/-- Both source formats give the same integer cost for every charge table and cut list. -/
theorem cost_fastRow {n i : ℕ} {segs : List (ℕ × ℕ)} (hsegs : ∀ ab ∈ segs, ab.2 ≤ n)
    (tb : Tables) (cuts : List ℕ) :
    cost tb n i (fastRow n i segs) cuts = cost tb n i (packedRow n i segs) cuts :=
  cost_congr_placed tb cuts (placedRow_fastRow hsegs)

/-- A passing fast lookup gives the real row inequality at every shift in a listed segment
and the prescribed unit charges on each sufficiently distant cut. -/
theorem rowOK_and_shoulders_of_cost_fastRow {n i s a b : ℕ} {segs : List (ℕ × ℕ)}
    (hsegs : ∀ ab ∈ segs, ab.2 ≤ n) (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b)
    (tb : Tables) (cuts : List ℕ) (ht : tb.finalTents = tableSpec.finalTents)
    (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536) (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    (hcost : cost tb n i (fastRow n i segs) cuts ≤ limit n) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * placedRow n i (fastRow n i segs)) cuts
    let z := fun j : Nodes n => (lane c j.val : ℝ) / 65536
    RowOK n i s z ∧ ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z := by
  rw [cost_fastRow hsegs tb cuts] at hcost
  rw [placedRow_fastRow hsegs]
  exact SegmentPack.rowOK_and_shoulders_of_cost_packedRow hmem has hsb tb cuts ht hn₀ hn₁ hcuts hcost

end ErdosSwarm.Erdos530Gap93.FastLookup
