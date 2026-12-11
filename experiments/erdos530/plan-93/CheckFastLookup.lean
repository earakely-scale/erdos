import ErdosSwarm

/-!
# Kernel checks for the placed fast lookup in the 93/100 certificate

The two end centers exercise both branches of placement. The clipping examples use the
physical shift endpoints from the independent shift enumeration in `combined_replay.py`.
The final record crosses the gap in the shift list and has a cut at distance 384.
-/

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap93.FastLookup
open ErdosSwarm.Erdos530Gap93.SegmentPack (packedRow)
open ErdosSwarm.Erdos530Gap94.GridCheck (low ones)
open ErdosSwarm.Erdos530Gap94.GridSound (lane)

example {n i : ℕ} {segs : List (ℕ × ℕ)} (hsegs : ∀ ab ∈ segs, ab.2 ≤ n) :
    placedRow n i (fastRow n i segs) = placedRow n i (packedRow n i segs) :=
  placedRow_fastRow hsegs

example {n i s a b : ℕ} {segs : List (ℕ × ℕ)} (hsegs : ∀ ab ∈ segs, ab.2 ≤ n)
    (hmem : (a, b) ∈ segs) (has : a ≤ s) (hsb : s ≤ b) (tb : Tables) (cuts : List ℕ)
    (ht : tb.finalTents = tableSpec.finalTents) (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536)
    (hcuts : ∀ q ∈ cuts, 192 ≤ q ∧ q + 192 ≤ n)
    (hcost : cost tb n i (fastRow n i segs) cuts ≤ limit n) :
    let c := decode tb (low (n + 1)) (ones (n + 1)) (8 * placedRow n i (fastRow n i segs)) cuts
    let z := fun j : Nodes n => (lane c j.val : ℝ) / 65536
    RowOK n i s z ∧ ∀ q ∈ cuts, 384 ≤ Nat.dist q i → Shoulder i q z :=
  rowOK_and_shoulders_of_cost_fastRow hsegs hmem has hsb tb cuts ht hn₀ hn₁ hcuts hcost

-- Compare the entire placed words at each end of the host.
example : placedRow 288 0 (fastRow 288 0 []) = placedRow 288 0 (packedRow 288 0 []) := by
  decide +kernel

example :
    let segs := [(0, 3), (264, 288)]
    placedRow 288 288 (fastRow 288 288 segs) = placedRow 288 288 (packedRow 288 288 segs) := by
  decide +kernel

-- Source lane zero represents node −91. Its padding differs, and placement drops it.
example :
    let fast := fastRow 288 100 [(0, 36)]
    let ref := packedRow 288 100 [(0, 36)]
    (lane fast 0, lane ref 0, lane (placedRow 288 100 fast) 65) = (8, 0, 688) := by
  decide +kernel

example : lane (placedRow 768 0 (fastRow 768 0 [(647, 649)])) 120 = 835 := by
  decide +kernel

-- Shift-list indices 0 through 430 at this center represent two physical segments.
example :
    let c := cost tableSpec 768 0 (fastRow 768 0 [(0, 327), (442, 544)]) [384]
    c = 866492616785992 ∧ c ≤ limit 768 := by decide +kernel

/--
info: 'ErdosSwarm.Erdos530Gap93.FastLookup.placedRow_fastRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms placedRow_fastRow

/--
info: 'ErdosSwarm.Erdos530Gap93.FastLookup.rowOK_and_shoulders_of_cost_fastRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rowOK_and_shoulders_of_cost_fastRow
